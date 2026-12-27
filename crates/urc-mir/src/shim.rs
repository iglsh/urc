//! MIR for functions the compiler provides rather than the source: calls through the `Fn*`
//! traits on closures and function pointers, and built-in `Clone`. Built per instance, so
//! every type in them is concrete.

use crate::mir::*;
use crate::mono::{Instance, InstanceKind};
use urc_hir::{DefId, DefKind, Mutability};
use urc_span::{Span, Symbol};
use urc_ty::collect::ClosureKind;
use urc_ty::infer::InferCtxt;
use urc_ty::traits::{
    Eval, NoClosures, ParamEnv, Solver, by_move_coroutine, closure_kind_from_args,
    closure_sig_from_args,
};
use urc_ty::{Args, Predicate, TraitRef, Ty, TyCtxt, TyKind};

struct ShimBuilder {
    locals: Vec<LocalDecl>,
    blocks: Vec<BasicBlockData>,
}

impl ShimBuilder {
    fn new(ret: Ty, params: &[Ty]) -> Self {
        let mut b = ShimBuilder {
            locals: Vec::new(),
            blocks: Vec::new(),
        };
        b.local(ret);
        for &p in params {
            b.local(p);
        }
        b.block();
        b
    }

    fn local(&mut self, ty: Ty) -> Local {
        self.locals.push(LocalDecl {
            ty,
            mutable: true,
            name: None,
            span: Span::DUMMY,
        });
        Local(self.locals.len() as u32 - 1)
    }

    fn block(&mut self) -> BasicBlock {
        self.blocks.push(BasicBlockData {
            scope: Scope::default(),
            stmts: Vec::new(),
            terminator: None,
        });
        BasicBlock(self.blocks.len() as u32 - 1)
    }

    fn assign(&mut self, bb: BasicBlock, p: Place, rv: Rvalue) {
        self.blocks[bb.index()].stmts.push(Statement {
            kind: StatementKind::Assign(p, rv),
            span: Span::DUMMY,
        });
    }

    fn terminate(&mut self, bb: BasicBlock, kind: TerminatorKind) {
        self.blocks[bb.index()].terminator = Some(Terminator {
            kind,
            span: Span::DUMMY,
        });
    }

    /// Calls `func(args)` into `dest` at the end of `bb`; returns the block after it.
    fn call(
        &mut self,
        bb: BasicBlock,
        func: Operand,
        args: Vec<Operand>,
        dest: Place,
    ) -> BasicBlock {
        let next = self.block();
        self.terminate(
            bb,
            TerminatorKind::Call {
                func,
                args,
                destination: dest,
                target: Some(next),
            },
        );
        next
    }

    fn finish(self, def: DefId, arg_count: usize) -> Body {
        Body {
            source: MirSource::Shim(def),
            locals: self.locals,
            arg_count,
            blocks: self.blocks,
            span: Span::DUMMY,
            c_variadic: false,
            unwind: None,
            required: Vec::new(),
            drop_order: Vec::new(),
        }
    }
}

/// Reified tuple struct and enum constructors also need executable bodies.
pub fn constructor_shim(tcx: &TyCtxt<'_>, def: DefId, args: Args) -> Option<Body> {
    let (adt, variant) = match tcx.hir.def_kind(def) {
        DefKind::Struct => (def, 0),
        DefKind::Variant => {
            let adt = tcx.hir.parent(def)?;
            (adt, tcx.adt_def(adt).variant_index(def)? as u32)
        }
        _ => return None,
    };
    let sig = tcx.fn_sig(def).subst(args);
    let inputs: Vec<_> = sig
        .inputs()
        .iter()
        .map(|t| crate::normalize_erasing(tcx, *t))
        .collect();
    let mut b = ShimBuilder::new(crate::normalize_erasing(tcx, sig.output()), &inputs);
    b.assign(
        BasicBlock::START,
        Place::ret(),
        Rvalue::Aggregate(
            AggregateKind::Adt(adt, variant, args, None),
            (0..inputs.len())
                .map(|i| Operand::Move(Place::local(Local(i as u32 + 1))))
                .collect(),
        ),
    );
    b.terminate(BasicBlock::START, TerminatorKind::Return);
    Some(b.finish(def, inputs.len()))
}

/// The MIR of a shim instance (`None` for other instances).
pub fn build_shim(tcx: &TyCtxt<'_>, inst: Instance) -> Option<Body> {
    match inst.kind {
        InstanceKind::VtableShim(method) => vtable_shim(tcx, method, inst.args),
        InstanceKind::ClosureCallShim(method) => closure_call_shim(tcx, method, inst.args),
        InstanceKind::FnPtrCallShim(method) => fn_ptr_call_shim(tcx, method, inst.args),
        InstanceKind::CloneShim => clone_shim(tcx, inst.args),
        InstanceKind::ClosureFnPointerShim => closure_fn_pointer_shim(inst.args),
        InstanceKind::FnPtrConversionShim(method) => {
            let sig = tcx.fn_sig(method).subst(inst.args);
            let mut b = ShimBuilder::new(sig.output(), sig.inputs());
            let mut value = Operand::Copy(Place::local(Local(1)));
            if let TyKind::FnDef(def, args) = *inst.args.ty(0).kind() {
                let sig = tcx.fn_sig(def).subst(args);
                let pointer = b.local(Ty::fn_ptr(sig));
                let reified = Rvalue::Cast(CastKind::ReifyFnPointer, value, Ty::fn_ptr(sig));
                b.assign(BasicBlock::START, Place::local(pointer), reified);
                value = Operand::Copy(Place::local(pointer));
            }
            b.assign(
                BasicBlock::START,
                Place::ret(),
                Rvalue::Cast(CastKind::Transmute, value, sig.output()),
            );
            b.terminate(BasicBlock::START, TerminatorKind::Return);
            Some(b.finish(method, 1))
        }
        InstanceKind::ReifyShim(method) => {
            let sig = tcx.fn_sig(method).subst(inst.args);
            let known = |ty: &Ty| crate::normalize_erasing(tcx, *ty);
            let inputs: Vec<Ty> = sig.inputs().iter().map(known).collect();
            let mut b = ShimBuilder::new(known(&sig.output()), &inputs);
            let item = Ty::new(TyKind::FnDef(method, inst.args));
            let args = (1..=inputs.len()).map(|i| Operand::Move(Place::local(Local(i as u32))));
            let next = b.call(
                BasicBlock::START,
                Operand::constant(item, ConstValue::ZeroSized),
                args.collect(),
                Place::ret(),
            );
            b.terminate(next, TerminatorKind::Return);
            Some(b.finish(method, inputs.len()))
        }
        InstanceKind::AllocatorShim {
            function,
            allocator,
        } => allocator_shim(tcx, function, allocator),
        _ => None,
    }
}

/// Move an unsized by-value receiver out of its erased address, then call the
/// ordinary concrete method using that method's normal value ABI.
fn vtable_shim(tcx: &TyCtxt<'_>, method: DefId, args: Args) -> Option<Body> {
    let sig = tcx.fn_sig(method).subst(args);
    let mut inputs: Vec<_> = sig
        .inputs()
        .iter()
        .map(|&ty| crate::normalize_erasing(tcx, ty))
        .collect();
    let receiver = *inputs.first()?;
    if receiver != args.ty(0) {
        return None;
    }
    inputs[0] = Ty::ptr(receiver, Mutability::Mut);
    let ret = crate::normalize_erasing(tcx, sig.output());
    let mut b = ShimBuilder::new(ret, &inputs);
    let mut call_args = vec![Operand::Move(Place::local(Local(1)).deref())];
    call_args
        .extend((2..=inputs.len()).map(|index| Operand::Move(Place::local(Local(index as u32)))));
    let next = b.call(
        BasicBlock::START,
        Operand::constant(Ty::fn_def(method, args), ConstValue::ZeroSized),
        call_args,
        Place::ret(),
    );
    b.terminate(next, TerminatorKind::Return);
    Some(b.finish(method, inputs.len()))
}

fn allocator_shim(tcx: &TyCtxt<'_>, function: DefId, allocator: Option<DefId>) -> Option<Body> {
    let method_name = tcx
        .hir
        .name(function)
        .as_str()
        .strip_prefix("__rust_")?
        .to_string();
    let find = |name: &str, path: &str| {
        tcx.hir
            .items
            .iter()
            .flatten()
            .find(|item| item.name.as_str() == name && tcx.def_path(item.def) == path)
            .map(|item| item.def)
    };
    let trait_def = find("GlobalAlloc", "core::alloc::global::GlobalAlloc")?;
    let allocator_ty = match allocator {
        Some(def) => tcx.type_of(def),
        None => Ty::adt(find("System", "std::alloc::System")?, Args::EMPTY),
    };
    let method = tcx.assoc_item(trait_def, Symbol::intern(&method_name), true)?;
    let sig = tcx.fn_sig(function);
    let mut b = ShimBuilder::new(sig.output(), sig.inputs());
    let bb = BasicBlock::START;
    let receiver_ty = Ty::reference(allocator_ty, Mutability::Not);
    let receiver = if let Some(def) = allocator {
        Operand::constant(receiver_ty, ConstValue::StaticRef(def))
    } else {
        let value = b.local(allocator_ty);
        let TyKind::Adt(def, args) = *allocator_ty.kind() else {
            return None;
        };
        b.assign(
            bb,
            Place::local(value),
            Rvalue::Aggregate(AggregateKind::Adt(def, 0, args, None), vec![]),
        );
        let reference = b.local(receiver_ty);
        b.assign(
            bb,
            Place::local(reference),
            Rvalue::Ref(Mutability::Not, Place::local(value)),
        );
        Operand::Move(Place::local(reference))
    };
    let layout_def = tcx.lang_item("alloc_layout")?;
    let layout = b.local(Ty::adt(layout_def, Args::EMPTY));
    let has_ptr = matches!(method_name.as_str(), "dealloc" | "realloc");
    let size = if has_ptr { 2 } else { 1 };
    let align = size + 1;
    let fields = tcx
        .adt_def(layout_def)
        .non_enum_variant()
        .fields
        .iter()
        .map(|field| match field.name.as_str() {
            "size" => Some(Operand::Copy(Place::local(Local(size)))),
            "align" => Some(Operand::Copy(Place::local(Local(align)))),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()?;
    b.assign(
        bb,
        Place::local(layout),
        Rvalue::Aggregate(AggregateKind::Adt(layout_def, 0, Args::EMPTY, None), fields),
    );
    let mut call_args = vec![receiver];
    if has_ptr {
        call_args.push(Operand::Copy(Place::local(Local(1))));
    }
    call_args.push(Operand::Move(Place::local(layout)));
    if method_name == "realloc" {
        call_args.push(Operand::Copy(Place::local(Local(4))));
    }
    let next = b.call(
        bb,
        Operand::constant(
            Ty::fn_def(method, Args::from_tys(&[allocator_ty])),
            ConstValue::ZeroSized,
        ),
        call_args,
        Place::ret(),
    );
    b.terminate(next, TerminatorKind::Return);
    Some(b.finish(function, sig.inputs().len()))
}

fn closure_fn_pointer_shim(args: Args) -> Option<Body> {
    let closure_ty = args.ty(0);
    let TyKind::Closure(closure, cargs) = *closure_ty.kind() else {
        return None;
    };
    let TyKind::FnPtr(sig) = *args.ty(1).kind() else {
        return None;
    };
    if !closure_upvars_empty(cargs) {
        return None;
    }
    let kind = closure_kind_from_args(cargs)?;
    let mut b = ShimBuilder::new(sig.output(), sig.inputs());
    let env = b.local(closure_ty);
    let env_arg = match kind {
        ClosureKind::FnOnce => Operand::Move(Place::local(env)),
        ClosureKind::Fn | ClosureKind::FnMut => {
            let m = if kind == ClosureKind::Fn {
                Mutability::Not
            } else {
                Mutability::Mut
            };
            let r = b.local(Ty::reference(closure_ty, m));
            b.assign(
                BasicBlock::START,
                Place::local(r),
                Rvalue::Ref(m, Place::local(env)),
            );
            Operand::Move(Place::local(r))
        }
    };
    let mut call_args = vec![env_arg];
    call_args
        .extend((0..sig.inputs().len()).map(|i| Operand::Move(Place::local(Local(i as u32 + 1)))));
    let next = b.call(
        BasicBlock::START,
        Operand::constant(closure_ty, ConstValue::ZeroSized),
        call_args,
        Place::ret(),
    );
    b.terminate(next, TerminatorKind::Return);
    Some(b.finish(closure.owner, sig.inputs().len()))
}

fn closure_upvars_empty(args: Args) -> bool {
    urc_ty::traits::closure_upvars_from_args(args).is_some_and(|upvars| upvars.is_empty())
}

/// Which of `call`, `call_mut`, `call_once` a method is.
fn method_kind(tcx: &TyCtxt<'_>, method: DefId) -> Option<ClosureKind> {
    let trait_ = tcx.assoc_container(method)?;
    tcx.fn_trait_kind(trait_)
        .or_else(|| tcx.async_fn_trait_kind(trait_))
}

/// `self` of `Fn::call` (`&F`), `FnMut::call_mut` (`&mut F`), `FnOnce::call_once` (`F`).
fn self_ty(kind: ClosureKind, f: Ty) -> Ty {
    match kind {
        ClosureKind::Fn => Ty::reference(f, Mutability::Not),
        ClosureKind::FnMut => Ty::reference(f, Mutability::Mut),
        ClosureKind::FnOnce => f,
    }
}

/// The argument tuple's fields, moved out one by one.
fn untuple(tuple_local: Local, tuple_ty: Ty) -> Vec<Operand> {
    let p = Place::local(tuple_local);
    tuple_ty
        .tuple_fields()
        .iter()
        .enumerate()
        .map(|(i, &t)| Operand::Move(p.field(i as u32, t)))
        .collect()
}

/// What to call to consume a closure whose coroutine borrows from it.
pub(crate) fn by_move_closure(c: urc_ty::ClosureRef, args: Args) -> Ty {
    let c = urc_ty::ClosureRef { by_move: true, ..c };
    Ty::new(TyKind::Closure(c, args))
}

/// `<closure as Fn*>::call*(self, (args…))`: the closure's body with its environment in the
/// form it takes it (`&C`, `&mut C` or `C`) and the arguments untupled.
fn closure_call_shim(tcx: &TyCtxt<'_>, method: DefId, args: Args) -> Option<Body> {
    let closure_ty = args.ty(0);
    let tuple_ty = args.ty(1);
    let TyKind::Closure(c, cargs) = *closure_ty.kind() else {
        return None;
    };
    let called_as = method_kind(tcx, method)?;
    let output = closure_sig_from_args(cargs)?.output();
    let by_move = (called_as == ClosureKind::FnOnce)
        .then(|| by_move_coroutine(c, output, |t| t))
        .flatten();
    let (closure_kind, callee_ty) = match by_move {
        Some(_) => (ClosureKind::FnOnce, by_move_closure(c, cargs)),
        None => (closure_kind_from_args(cargs)?, closure_ty),
    };
    let ret = crate::normalize_erasing(tcx, by_move.unwrap_or(output));
    let mut b = ShimBuilder::new(ret, &[self_ty(called_as, closure_ty), tuple_ty]);
    let this = Local(1);
    let bb = BasicBlock::START;
    let env = if called_as == closure_kind {
        Operand::Move(Place::local(this))
    } else {
        // A closure called as a trait it more than implements: borrow the environment.
        let m = if closure_kind == ClosureKind::FnMut {
            Mutability::Mut
        } else {
            Mutability::Not
        };
        let place = if called_as == ClosureKind::FnOnce {
            Place::local(this)
        } else {
            Place::local(this).deref()
        };
        let r = b.local(Ty::reference(closure_ty, m));
        b.assign(bb, Place::local(r), Rvalue::Ref(m, place));
        Operand::Move(Place::local(r))
    };
    let mut call_args = vec![env];
    call_args.extend(untuple(Local(2), tuple_ty));
    let func = Operand::constant(callee_ty, ConstValue::ZeroSized);
    let mut next = b.call(bb, func, call_args, Place::ret());
    // `call_once` on a closure that borrowed its environment: the environment ends here.
    if called_as == ClosureKind::FnOnce && closure_kind != ClosureKind::FnOnce {
        let after = b.block();
        b.terminate(
            next,
            TerminatorKind::Drop {
                place: Place::local(this),
                target: after,
                shallow: false,
            },
        );
        next = after;
    }
    b.terminate(next, TerminatorKind::Return);
    Some(b.finish(method, 2))
}

/// `<fn item or fn pointer as Fn*>::call*(self, (args…))`: a direct call.
fn fn_ptr_call_shim(tcx: &TyCtxt<'_>, method: DefId, args: Args) -> Option<Body> {
    let f = args.ty(0);
    let tuple_ty = args.ty(1);
    let called_as = method_kind(tcx, method)?;
    let sig = match *f.kind() {
        TyKind::FnDef(d, a) => tcx.fn_sig(d).subst(a),
        TyKind::FnPtr(sig) => sig,
        _ => return None,
    };
    let ret = crate::normalize_erasing(tcx, sig.output());
    let mut b = ShimBuilder::new(ret, &[self_ty(called_as, f), tuple_ty]);
    let this = Place::local(Local(1));
    let bb = BasicBlock::START;
    let call_args = untuple(Local(2), tuple_ty);
    match *f.kind() {
        // Tuple struct and variant constructors build the value.
        TyKind::FnDef(d, cargs)
            if matches!(tcx.hir.def_kind(d), DefKind::Struct | DefKind::Variant) =>
        {
            let (adt, v) = match tcx.hir.def_kind(d) {
                DefKind::Variant => {
                    let adt = tcx.hir.parent(d)?;
                    (adt, tcx.adt_def(adt).variant_index(d).unwrap_or(0) as u32)
                }
                _ => (d, 0),
            };
            b.assign(
                bb,
                Place::ret(),
                Rvalue::Aggregate(AggregateKind::Adt(adt, v, cargs, None), call_args),
            );
            b.terminate(bb, TerminatorKind::Return);
        }
        TyKind::FnDef(..) => {
            let next = b.call(
                bb,
                Operand::constant(f, ConstValue::ZeroSized),
                call_args,
                Place::ret(),
            );
            b.terminate(next, TerminatorKind::Return);
        }
        _ => {
            let callee = if called_as == ClosureKind::FnOnce {
                this
            } else {
                this.deref()
            };
            let next = b.call(bb, Operand::Copy(callee), call_args, Place::ret());
            b.terminate(next, TerminatorKind::Return);
        }
    }
    Some(b.finish(method, 2))
}

fn is_copy(tcx: &TyCtxt<'_>, t: Ty) -> bool {
    let Some(copy) = tcx.lang_item("copy") else {
        return false;
    };
    let infcx = InferCtxt::new(tcx);
    let env = ParamEnv::empty();
    let solver = Solver::new(tcx, &infcx, &env, &NoClosures).revealing();
    solver.evaluate(Predicate::Trait(TraitRef::new(copy, Args::from_tys(&[t])))) == Eval::Holds
}

/// `Clone::clone(&self)` for tuples, closures and function types: a copy when the type is
/// `Copy`, else each field cloned.
fn clone_shim(tcx: &TyCtxt<'_>, args: Args) -> Option<Body> {
    let t = args.ty(0);
    let clone_trait = tcx.lang_item("clone")?;
    let clone_fn = tcx.assoc_item(clone_trait, Symbol::intern("clone"), true)?;
    let mut b = ShimBuilder::new(t, &[Ty::reference(t, Mutability::Not)]);
    let src = Place::local(Local(1)).deref();
    let mut bb = BasicBlock::START;
    let fields: Vec<Ty> = match *t.kind() {
        TyKind::Tuple(_) => t.tuple_fields().to_vec(),
        TyKind::Closure(_, cargs) => urc_ty::traits::closure_upvars_from_args(cargs)?,
        _ => Vec::new(),
    };
    if fields.is_empty() || is_copy(tcx, t) {
        b.assign(bb, Place::ret(), Rvalue::Use(Operand::Copy(src)));
    } else {
        let mut ops = Vec::with_capacity(fields.len());
        for (i, &ft) in fields.iter().enumerate() {
            let field = src.field(i as u32, ft);
            if is_copy(tcx, ft) {
                ops.push(Operand::Copy(field));
                continue;
            }
            let r = b.local(Ty::reference(ft, Mutability::Not));
            b.assign(bb, Place::local(r), Rvalue::Ref(Mutability::Not, field));
            let v = b.local(ft);
            let func = Operand::constant(
                Ty::fn_def(clone_fn, Args::from_tys(&[ft])),
                ConstValue::ZeroSized,
            );
            bb = b.call(
                bb,
                func,
                vec![Operand::Move(Place::local(r))],
                Place::local(v),
            );
            ops.push(Operand::Move(Place::local(v)));
        }
        let kind = match *t.kind() {
            TyKind::Closure(c, cargs) => AggregateKind::Closure(c, cargs),
            _ => AggregateKind::Tuple,
        };
        b.assign(bb, Place::ret(), Rvalue::Aggregate(kind, ops));
    }
    b.terminate(bb, TerminatorKind::Return);
    Some(b.finish(clone_fn, 1))
}
