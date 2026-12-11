//! Bounded, symbolic MIR evaluation for integer layout constants. This layer
//! cannot depend on native code generation: layouts are needed to generate it.
use crate::layout::LayoutCx;
use crate::mir::*;
use crate::mono::{InstanceKind, MirKey, MonoCtxt};
use urc_hir::{self as hir, BodyId};
use urc_ty::{Args, Const, ConstKind, Ty, TyKind};
use std::cell::RefCell;
use std::rc::Rc;

#[derive(Clone)]
enum Value {
    Uninit,
    Bits(u128),
    Aggregate(Vec<Value>, u32),
    Ref(Address),
}
#[derive(Clone)]
struct Address {
    root: Rc<RefCell<Value>>,
    path: Vec<usize>,
}
impl Address {
    fn read(&self) -> Option<Value> {
        let root = self.root.borrow();
        let mut value = &*root;
        for index in &self.path {
            let Value::Aggregate(fields, _) = value else {
                return None;
            };
            value = fields.get(*index)?;
        }
        (!matches!(value, Value::Uninit)).then(|| value.clone())
    }
    fn write(&self, value: Value) -> Option<()> {
        let mut root = self.root.borrow_mut();
        let mut dest = &mut *root;
        for index in &self.path {
            let Value::Aggregate(fields, _) = dest else {
                return None;
            };
            dest = fields.get_mut(*index)?;
        }
        *dest = value;
        Some(())
    }
}
fn bits(value: Value) -> Option<u128> {
    if let Value::Bits(value) = value {
        Some(value)
    } else {
        None
    }
}

pub fn eval(layout: &LayoutCx<'_, '_>, mcx: &MonoCtxt<'_, '_>, c: Const) -> Option<u64> {
    let ConstKind::Unevaluated { body, args, .. } = c.kind() else {
        return None;
    };
    let mut fuel = 100_000;
    let value = Frame::run(layout, mcx, BodyId(body), args, Vec::new(), &mut fuel, 0)?;
    u64::try_from(bits(value)?).ok()
}

struct Frame<'a, 'm, 'h> {
    layout: &'a LayoutCx<'m, 'h>,
    mcx: &'a MonoCtxt<'m, 'h>,
    body: std::sync::Arc<Body>,
    args: Args,
    locals: Vec<Rc<RefCell<Value>>>,
}
impl<'a, 'm, 'h> Frame<'a, 'm, 'h> {
    fn ty(&self, ty: Ty) -> Ty {
        crate::monomorphize(self.layout.tcx, self.args, ty)
    }
    fn operand_ty(&self, value: &Operand) -> Ty {
        self.ty(match value {
            Operand::Constant(c) => c.ty,
            Operand::Copy(p) | Operand::Move(p) => {
                crate::mono::place_ty(self.layout.tcx, &self.body, p)
            }
        })
    }
    fn address(&self, place: &Place) -> Option<Address> {
        let mut address = Address {
            root: self.locals.get(place.local.index())?.clone(),
            path: Vec::new(),
        };
        for part in &place.projection {
            match part {
                PlaceElem::Deref => {
                    let Value::Ref(pointer) = address.read()? else {
                        return None;
                    };
                    address = pointer;
                }
                PlaceElem::Field(i, _) => address.path.push(*i as usize),
                PlaceElem::Downcast(v) => {
                    if !matches!(address.read()?, Value::Aggregate(_, variant) if variant == *v) {
                        return None;
                    }
                }
                PlaceElem::Index(local) => address.path.push(
                    usize::try_from(bits(self.locals.get(local.index())?.borrow().clone())?)
                        .ok()?,
                ),
                PlaceElem::ConstantIndex {
                    offset, from_end, ..
                } => {
                    let Value::Aggregate(fields, _) = address.read()? else {
                        return None;
                    };
                    let index = usize::try_from(*offset).ok()?;
                    address.path.push(if *from_end {
                        fields.len().checked_sub(index)?
                    } else {
                        index
                    });
                }
                _ => return None,
            }
        }
        Some(address)
    }
    fn operand(&self, operand: &Operand, fuel: &mut u64, depth: u32) -> Option<Value> {
        match operand {
            Operand::Copy(p) | Operand::Move(p) => self.address(p)?.read(),
            Operand::Constant(c) => match &c.kind {
                ConstValue::Scalar(v) => Some(Value::Bits(*v)),
                ConstValue::ZeroSized => Some(Value::Aggregate(Vec::new(), 0)),
                ConstValue::Bytes(bytes) => {
                    *fuel = fuel.checked_sub(bytes.len() as u64)?;
                    let value = Value::Aggregate(
                        bytes.iter().map(|b| Value::Bits(*b as u128)).collect(),
                        0,
                    );
                    if matches!(self.ty(c.ty).kind(), TyKind::Ref(..)) {
                        Some(Value::Ref(Address {
                            root: Rc::new(RefCell::new(value)),
                            path: Vec::new(),
                        }))
                    } else {
                        Some(value)
                    }
                }
                ConstValue::Item(def, args) => Self::run(
                    self.layout,
                    self.mcx,
                    self.mcx.body_of(*def)?,
                    args.subst(self.args),
                    Vec::new(),
                    fuel,
                    depth + 1,
                ),
                ConstValue::Unevaluated(c) => match c.subst(self.args).kind() {
                    ConstKind::Value(v) => Some(Value::Bits(v)),
                    ConstKind::Unevaluated { body, args, .. } => Self::run(
                        self.layout,
                        self.mcx,
                        BodyId(body),
                        args,
                        Vec::new(),
                        fuel,
                        depth + 1,
                    ),
                    _ => None,
                },
                _ => None,
            },
        }
    }
    fn rvalue(&self, value: &Rvalue, fuel: &mut u64, depth: u32) -> Option<Value> {
        match value {
            Rvalue::Use(v) => self.operand(v, fuel, depth),
            Rvalue::Ref(_, p) | Rvalue::RawPtr(_, p) => Some(Value::Ref(self.address(p)?)),
            Rvalue::Aggregate(kind, values) => Some(Value::Aggregate(
                values
                    .iter()
                    .map(|v| self.operand(v, fuel, depth))
                    .collect::<Option<_>>()?,
                match kind {
                    AggregateKind::Adt(_, v, _, _) => *v,
                    _ => 0,
                },
            )),
            Rvalue::Repeat(v, count) => {
                let ConstKind::Value(n) = count.subst(self.args).kind() else {
                    return None;
                };
                *fuel = fuel.checked_sub(u64::try_from(n).ok()?)?;
                Some(Value::Aggregate(
                    vec![self.operand(v, fuel, depth)?; usize::try_from(n).ok()?],
                    0,
                ))
            }
            Rvalue::Len(p) => {
                let Value::Aggregate(fields, _) = self.address(p)?.read()? else {
                    return None;
                };
                Some(Value::Bits(fields.len() as u128))
            }
            Rvalue::Discriminant(p) => {
                let Value::Aggregate(_, variant) = self.address(p)?.read()? else {
                    return None;
                };
                let TyKind::Adt(def, _) = *self
                    .ty(crate::mono::place_ty(self.layout.tcx, &self.body, p))
                    .kind()
                else {
                    return None;
                };
                Some(Value::Bits(
                    *self
                        .layout
                        .discriminants(&self.layout.tcx.adt_def(def))
                        .get(variant as usize)? as u128,
                ))
            }
            Rvalue::Cast(CastKind::IntToInt, v, target) => {
                let mut source = self.operand_ty(v);
                let value = self.operand(v, fuel, depth)?;
                let mut value = if let TyKind::Adt(def, _) = *source.kind() {
                    source = crate::discriminant_ty(&self.layout.tcx.adt_def(def));
                    match value {
                        Value::Aggregate(_, variant) => *self
                            .layout
                            .discriminants(&self.layout.tcx.adt_def(def))
                            .get(variant as usize)?
                            as u128,
                        other => bits(other)?,
                    }
                } else {
                    bits(value)?
                };
                if source.is_signed() {
                    value = urc_ty::consteval::sext(value, source, self.layout.tcx.pointer_width)
                        as u128;
                }
                Some(Value::Bits(mask(
                    value,
                    self.ty(*target),
                    self.layout.tcx.pointer_width,
                )))
            }
            Rvalue::Cast(CastKind::Unsize, v, _) => {
                // Slice metadata is derived from the referenced array, rather
                // than stored as native pointer bytes in this evaluator.
                let value = self.operand(v, fuel, depth)?;
                if matches!(&value, Value::Ref(p) if matches!(p.read(), Some(Value::Aggregate(..))))
                {
                    Some(value)
                } else {
                    None
                }
            }
            Rvalue::Cast(CastKind::PtrToPtr, v, target) => {
                let pointee = |t: Ty| match *t.kind() {
                    TyKind::Ref(t, _) | TyKind::RawPtr(t, _) => Some(t),
                    _ => None,
                };
                if pointee(self.operand_ty(v))? != pointee(self.ty(*target))? {
                    return None;
                }
                self.operand(v, fuel, depth)
            }
            Rvalue::UnaryOp(op, v) => {
                if *op == UnOp::PtrMetadata {
                    let Value::Ref(pointer) = self.operand(v, fuel, depth)? else {
                        return None;
                    };
                    let Value::Aggregate(fields, _) = pointer.read()? else {
                        return None;
                    };
                    return Some(Value::Bits(fields.len() as u128));
                }
                let value = bits(self.operand(v, fuel, depth)?)?;
                let ty = self.operand_ty(v);
                Some(Value::Bits(mask(
                    match op {
                        UnOp::Neg => value.wrapping_neg(),
                        UnOp::Not if ty == Ty::BOOL => (value == 0) as u128,
                        UnOp::Not => !value,
                        _ => return None,
                    },
                    ty,
                    self.layout.tcx.pointer_width,
                )))
            }
            Rvalue::BinaryOp(op, a, b) | Rvalue::CheckedBinaryOp(op, a, b) => {
                let ty = self.operand_ty(a);
                let (a, b) = (
                    bits(self.operand(a, fuel, depth)?)?,
                    bits(self.operand(b, fuel, depth)?)?,
                );
                let hir_op = match op {
                    BinOp::Add => hir::BinOpKind::Add,
                    BinOp::Sub => hir::BinOpKind::Sub,
                    BinOp::Mul => hir::BinOpKind::Mul,
                    BinOp::Div => hir::BinOpKind::Div,
                    BinOp::Rem => hir::BinOpKind::Rem,
                    BinOp::BitXor => hir::BinOpKind::BitXor,
                    BinOp::BitAnd => hir::BinOpKind::BitAnd,
                    BinOp::BitOr => hir::BinOpKind::BitOr,
                    BinOp::Shl => hir::BinOpKind::Shl,
                    BinOp::Shr => hir::BinOpKind::Shr,
                    BinOp::Eq => hir::BinOpKind::Eq,
                    BinOp::Ne => hir::BinOpKind::Ne,
                    BinOp::Lt => hir::BinOpKind::Lt,
                    BinOp::Le => hir::BinOpKind::Le,
                    BinOp::Gt => hir::BinOpKind::Gt,
                    BinOp::Ge => hir::BinOpKind::Ge,
                    _ => return None,
                };
                let pw = self.layout.tcx.pointer_width;
                let (result, _) = urc_ty::consteval::eval_binary_bits(hir_op, a, ty, b, pw)?;
                if matches!(value, Rvalue::CheckedBinaryOp(..)) {
                    Some(Value::Aggregate(
                        vec![
                            Value::Bits(result),
                            Value::Bits(overflow(*op, a, b, ty, pw)? as u128),
                        ],
                        0,
                    ))
                } else {
                    Some(Value::Bits(result))
                }
            }
            _ => None,
        }
    }
    fn run(
        layout: &'a LayoutCx<'m, 'h>,
        mcx: &'a MonoCtxt<'m, 'h>,
        body: BodyId,
        args: Args,
        inputs: Vec<Value>,
        fuel: &mut u64,
        depth: u32,
    ) -> Option<Value> {
        if depth >= 64 || *fuel == 0 {
            return None;
        }
        let body = mcx.mir(MirKey::Body(body));
        if std::env::var_os("URC_DEBUG_LAYOUT_CONST").is_some() {
            eprintln!(
                "layout constant {:?} {:?}: {body:#?}",
                body.source,
                args.as_slice()
            );
        }
        if layout.tcx.dcx.has_errors() || body.arg_count != inputs.len() {
            return None;
        }
        let locals: Vec<_> = (0..body.locals.len())
            .map(|_| Rc::new(RefCell::new(Value::Uninit)))
            .collect();
        for (i, input) in inputs.into_iter().enumerate() {
            *locals.get(i + 1)?.borrow_mut() = input;
        }
        let frame = Self {
            layout,
            mcx,
            body,
            args,
            locals,
        };
        let mut block = BasicBlock::START;
        loop {
            *fuel = fuel.checked_sub(1)?;
            let bb = frame.body.blocks.get(block.index())?;
            for stmt in &bb.stmts {
                *fuel = fuel.checked_sub(1)?;
                match &stmt.kind {
                    StatementKind::Assign(place, value) => frame
                        .address(place)?
                        .write(frame.rvalue(value, fuel, depth)?)?,
                    StatementKind::Nop
                    | StatementKind::StorageLive(_)
                    | StatementKind::StorageDead(_) => {}
                    _ => return None,
                }
            }
            block = match &bb.terminator.as_ref()?.kind {
                TerminatorKind::Return => {
                    return frame.locals.first()?.borrow().clone().into_initialized();
                }
                TerminatorKind::Goto(next) => *next,
                TerminatorKind::SwitchInt {
                    discr,
                    targets,
                    otherwise,
                } => {
                    let value = bits(frame.operand(discr, fuel, depth)?)?;
                    targets
                        .iter()
                        .find(|(v, _)| *v == value)
                        .map_or(*otherwise, |(_, b)| *b)
                }
                TerminatorKind::Assert {
                    cond,
                    expected,
                    target,
                    ..
                } => {
                    if (bits(frame.operand(cond, fuel, depth)?)? != 0) != *expected {
                        return None;
                    }
                    *target
                }
                TerminatorKind::Call {
                    func,
                    args,
                    destination,
                    target: Some(next),
                } => {
                    let TyKind::FnDef(def, arguments) = *frame.operand_ty(func).kind() else {
                        return None;
                    };
                    let instance = mcx.resolve(def, arguments)?;
                    let value = match instance.kind {
                        InstanceKind::Intrinsic(def) => {
                            match (layout.tcx.hir.name(def).as_str(), args.as_slice()) {
                                (
                                    name @ ("ctpop" | "ctlz" | "cttz" | "ctlz_nonzero"
                                    | "cttz_nonzero" | "bitreverse" | "bswap"),
                                    [input],
                                ) => {
                                    let ty = frame.operand_ty(input);
                                    let width =
                                        urc_ty::consteval::int_bits(ty, layout.tcx.pointer_width);
                                    let value = mask(
                                        bits(frame.operand(input, fuel, depth)?)?,
                                        ty,
                                        layout.tcx.pointer_width,
                                    );
                                    if name.ends_with("nonzero") && value == 0 {
                                        return None;
                                    }
                                    Value::Bits(match name {
                                        "ctpop" => value.count_ones() as u128,
                                        "ctlz" | "ctlz_nonzero" => {
                                            (value.leading_zeros() - (128 - width)) as u128
                                        }
                                        "cttz" | "cttz_nonzero" => {
                                            value.trailing_zeros().min(width) as u128
                                        }
                                        "bitreverse" => value.reverse_bits() >> (128 - width),
                                        _ => value.swap_bytes() >> (128 - width),
                                    })
                                }
                                ("overflow_checks", []) => Value::Bits(1),
                                ("size_of" | "align_of" | "min_align_of", []) => {
                                    let l = layout.layout_of(instance.args.ty(0)).ok()?;
                                    Value::Bits(if layout.tcx.hir.name(def).as_str() == "size_of" {
                                        l.size as u128
                                    } else {
                                        l.align as u128
                                    })
                                }
                                ("ptr_metadata", [pointer])
                                    if matches!(
                                        instance.args.ty(0).kind(),
                                        TyKind::Slice(_) | TyKind::Str
                                    ) =>
                                {
                                    let Value::Ref(pointer) =
                                        frame.operand(pointer, fuel, depth)?
                                    else {
                                        return None;
                                    };
                                    let Value::Aggregate(fields, _) = pointer.read()? else {
                                        return None;
                                    };
                                    Value::Bits(fields.len() as u128)
                                }
                                ("transmute" | "transmute_unchecked", [input]) => {
                                    let source = frame.operand_ty(input);
                                    let target = frame.ty(crate::mono::place_ty(
                                        layout.tcx,
                                        &frame.body,
                                        destination,
                                    ));
                                    let bytes = |ty: Ty| matches!(ty.kind(), TyKind::Ref(p, _) if matches!(p.kind(), TyKind::Str | TyKind::Slice(Ty::U8)));
                                    if !bytes(source) || !bytes(target) {
                                        return None;
                                    }
                                    frame.operand(input, fuel, depth)?
                                }
                                _ => return None,
                            }
                        }
                        InstanceKind::Item(def) => {
                            let item = layout.tcx.hir.get_item(def)?;
                            let hir::ItemKind::Fn(function) = &item.kind else {
                                return None;
                            };
                            if !function.sig.is_const {
                                return None;
                            }
                            let values = args
                                .iter()
                                .map(|v| frame.operand(v, fuel, depth))
                                .collect::<Option<_>>()?;
                            Self::run(
                                layout,
                                mcx,
                                function.body?,
                                instance.args,
                                values,
                                fuel,
                                depth + 1,
                            )?
                        }
                        _ => return None,
                    };
                    frame.address(destination)?.write(value)?;
                    *next
                }
                _ => return None,
            };
        }
    }
}
impl Value {
    fn into_initialized(self) -> Option<Self> {
        (!matches!(self, Self::Uninit)).then_some(self)
    }
}
fn mask(value: u128, ty: Ty, pw: u32) -> u128 {
    let width = urc_ty::consteval::int_bits(ty, pw);
    if width == 128 {
        value
    } else {
        value & ((1_u128 << width) - 1)
    }
}
fn overflow(op: BinOp, a: u128, b: u128, ty: Ty, pw: u32) -> Option<bool> {
    let width = urc_ty::consteval::int_bits(ty, pw);
    if matches!(op, BinOp::Shl | BinOp::Shr) {
        return Some(b >= width as u128);
    }
    if ty.is_signed() {
        let a = urc_ty::consteval::sext(a, ty, pw);
        let b = urc_ty::consteval::sext(b, ty, pw);
        let result = match op {
            BinOp::Add => a.checked_add(b),
            BinOp::Sub => a.checked_sub(b),
            BinOp::Mul => a.checked_mul(b),
            _ => return None,
        };
        Some(result.is_none_or(|v| {
            width != 128 && (v < -(1_i128 << (width - 1)) || v >= 1_i128 << (width - 1))
        }))
    } else {
        let result = match op {
            BinOp::Add => a.checked_add(b),
            BinOp::Sub => a.checked_sub(b),
            BinOp::Mul => a.checked_mul(b),
            _ => return None,
        };
        Some(result.is_none_or(|v| mask(v, ty, pw) != v))
    }
}
