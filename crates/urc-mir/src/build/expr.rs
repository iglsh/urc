//! Expressions to MIR.

use super::{Builder, LoopScope};
use crate::mir::*;
use std::sync::Arc;
use urc_hir as hir;
use urc_hir::{BinOpKind, BorrowKind, DefKind, ExprId, ExprKind, Mutability, Res};
use urc_span::Span;
use urc_syntax::token::LitKind;
use urc_ty::consteval::is_skipped_space;
use urc_ty::regions::{Callee, Written};
use urc_ty::typeck::{Adjust, Adjustment};
use urc_ty::{Args, Const, ConstKind, Ty, TyKind};

/// A value being built: a place to read from, or an operand.
pub(crate) enum Val {
    Place(Place),
    Op(Operand),
}

impl<'a, 'h> Builder<'a, 'h> {
    /// Coroutine frame assignments include initialization, so their cleanup
    /// pass cannot treat all projected writes as replacement. Identify the
    /// explicit user writes that cross a reference/raw-pointer boundary.
    fn async_borrowed_assignment(&self, place: &Place) -> bool {
        if self.coroutine.is_none() {
            return false;
        }
        let mut ty = self.norm(self.locals[place.local.index()].ty);
        for (index, projection) in place.projection.iter().enumerate() {
            // Captures live behind poll's Pin<&mut Self>: _1.0.deref.
            // That frame access alone does not make an owned capture borrowed.
            let frame = place.local == Local(1) && index == 1;
            if *projection == PlaceElem::Deref
                && !frame
                && matches!(ty.kind(), TyKind::Ref(..) | TyKind::RawPtr(..))
            {
                return true;
            }
            ty = self.norm(crate::mono::projection_ty(self.tcx, ty, projection));
        }
        false
    }

    pub(super) fn span_of(&self, e: ExprId) -> Span {
        self.hir.expr(e).span
    }

    pub(super) fn adjustments(&self, e: ExprId) -> Vec<Adjustment> {
        self.tr.adjustments.get(&e).cloned().unwrap_or_default()
    }

    // ---------------------------------------------------------------------------------------
    // Entry points

    /// Evaluates `e` (adjustments included) into `dest`; returns the block after.
    pub(crate) fn expr_into(&mut self, dest: Place, block: BasicBlock, e: ExprId) -> BasicBlock {
        if self.tr.adjustments.contains_key(&e) {
            let span = self.span_of(e);
            let (b, op) = self.as_operand(block, e);
            self.assign(b, dest, Rvalue::Use(op), span);
            return b;
        }
        self.expr_into_unadjusted(dest, block, e)
    }

    pub(crate) fn as_operand(&mut self, block: BasicBlock, e: ExprId) -> (BasicBlock, Operand) {
        let ty = self.expr_ty_adjusted(e);
        let (b, v) = self.as_val(block, e, false);
        match v {
            Val::Op(o) => (b, o),
            Val::Place(p) => {
                let operand = self.operand_from_place(p, ty);
                self.note_operand(b, &operand, e);
                (b, operand)
            }
        }
    }

    pub(crate) fn as_place(
        &mut self,
        block: BasicBlock,
        e: ExprId,
        mutable: bool,
    ) -> (BasicBlock, Place) {
        let ty = self.expr_ty_adjusted(e);
        let (b, v) = self.as_val(block, e, mutable);
        match v {
            Val::Place(p) => (b, p),
            Val::Op(o) => {
                let t = self.new_local(ty, None, self.span_of(e), true);
                let scope = self.scope_of(e);
                self.scopes[scope].push(t);
                self.assign(b, Place::local(t), Rvalue::Use(o), self.span_of(e));
                (b, Place::local(t))
            }
        }
    }

    /// An operand in a temporary local (for indices, which must be locals).
    fn as_local_operand(&mut self, block: BasicBlock, e: ExprId) -> (BasicBlock, Local) {
        let ty = self.expr_ty_adjusted(e);
        let (b, op) = self.as_operand(block, e);
        let t = self.temp(ty, self.span_of(e));
        self.assign(b, Place::local(t), Rvalue::Use(op), self.span_of(e));
        (b, t)
    }

    fn as_val(&mut self, block: BasicBlock, e: ExprId, mutable: bool) -> (BasicBlock, Val) {
        let adjs = self.adjustments(e);
        // A `&mut` borrow among the adjustments makes the place before it mutable.
        let needs_mut = mutable
            || adjs.iter().any(|a| {
                matches!(
                    a.kind,
                    Adjust::Borrow(Mutability::Mut) | Adjust::RawBorrow(Mutability::Mut)
                )
            });
        // Method receivers can borrow a promotable temporary implicitly, e.g.
        // `["true", "false"].iter()`. Keeping the array on this stack would
        // leave a returned iterator pointing into an expired frame.
        let promoted = !needs_mut
            && adjs
                .first()
                .is_some_and(|a| matches!(a.kind, Adjust::Borrow(Mutability::Not)))
            && self.promotable(e, false);
        if !needs_mut
            && !promoted
            && (adjs.first()).is_some_and(|a| matches!(a.kind, Adjust::Borrow(Mutability::Not)))
            && let Some(base) = self.promotable_base(e)
        {
            self.promoted_bases.push(base);
        }
        let (mut b, mut v) = if promoted {
            (
                block,
                Val::Op(Operand::constant(
                    self.norm(adjs[0].target),
                    ConstValue::Expr(self.body_id, e, None),
                )),
            )
        } else {
            self.as_val_unadjusted(block, e, needs_mut)
        };
        let span = self.span_of(e);
        for (i, a) in adjs.iter().enumerate() {
            if promoted && i == 0 {
                continue;
            }
            let later_mut = mutable
                || adjs[i + 1..].iter().any(|a| {
                    matches!(
                        a.kind,
                        Adjust::Borrow(Mutability::Mut) | Adjust::RawBorrow(Mutability::Mut)
                    )
                });
            let target = self.norm(a.target);
            match a.kind {
                Adjust::Deref(None) => {
                    let (nb, p) = self.val_to_place(b, v, e);
                    b = nb;
                    v = Val::Place(p.deref());
                }
                Adjust::Deref(Some(o)) => {
                    let (nb, p) = self.val_to_place(b, v, e);
                    b = nb;
                    let (nb, p) = self.overloaded_deref(
                        b,
                        p,
                        o.method,
                        o.args,
                        later_mut || o.mutbl == Mutability::Mut,
                        target,
                        span,
                    );
                    b = nb;
                    v = Val::Place(p);
                }
                Adjust::Borrow(m) => {
                    let (nb, p) = self.val_to_place(b, v, e);
                    b = nb;
                    let t = self.temp(target, span);
                    self.assign(b, Place::local(t), Rvalue::Ref(m, p), span);
                    v = Val::Place(Place::local(t));
                }
                Adjust::RawBorrow(m) => {
                    let (nb, p) = self.val_to_place(b, v, e);
                    b = nb;
                    let t = self.temp(target, span);
                    self.assign(b, Place::local(t), Rvalue::RawPtr(m, p), span);
                    v = Val::Place(Place::local(t));
                }
                Adjust::Unsize
                | Adjust::ReifyFnPointer
                | Adjust::ClosureFnPointer
                | Adjust::SafeToUnsafeFnPointer
                | Adjust::MutToConstPointer => {
                    let kind = match a.kind {
                        Adjust::Unsize => CastKind::Unsize,
                        Adjust::ReifyFnPointer => CastKind::ReifyFnPointer,
                        Adjust::ClosureFnPointer => CastKind::ClosureFnPointer,
                        _ => CastKind::PtrToPtr,
                    };
                    let src_ty = if i == 0 {
                        self.expr_ty(e)
                    } else {
                        self.norm(adjs[i - 1].target)
                    };
                    let op = self.val_to_operand(v, src_ty);
                    let t = self.temp(target, span);
                    self.assign(b, Place::local(t), Rvalue::Cast(kind, op, target), span);
                    v = Val::Place(Place::local(t));
                }
                Adjust::NeverToAny => {
                    // The expression diverged; whatever follows is unreachable.
                    // Keep an inline constant operand for compile-time validation.
                    if let Val::Op(Operand::Constant(c)) = &v
                        && matches!(c.kind, ConstValue::Expr(..))
                    {
                        let (next, _) = self.val_to_place(b, v, e);
                        b = next;
                    }
                    let t = self.temp(target, span);
                    v = Val::Place(Place::local(t));
                }
            }
        }
        (b, v)
    }

    fn val_to_place(&mut self, block: BasicBlock, v: Val, e: ExprId) -> (BasicBlock, Place) {
        match v {
            Val::Place(p) => (block, p),
            Val::Op(o) => {
                let ty = match &o {
                    Operand::Constant(c) => c.ty,
                    _ => Ty::ERROR,
                };
                let span = self.span_of(e);
                let t = self.new_local(ty, None, span, true);
                let scope = self.scope_of(e);
                self.scopes[scope].push(t);
                self.assign(block, Place::local(t), Rvalue::Use(o), span);
                (block, Place::local(t))
            }
        }
    }

    fn val_to_operand(&self, v: Val, ty: Ty) -> Operand {
        match v {
            Val::Op(o) => o,
            Val::Place(p) => self.operand_from_place(p, ty),
        }
    }

    /// `*Deref::deref(&place)` (or `deref_mut`).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn overloaded_deref(
        &mut self,
        block: BasicBlock,
        place: Place,
        method: urc_hir::DefId,
        args: Args,
        mutable: bool,
        target: Ty,
        span: Span,
    ) -> (BasicBlock, Place) {
        let (method, m) = if mutable && self.has_mutable("deref_mut", args) {
            let dm = self
                .tcx
                .lang_item("deref_mut")
                .and_then(|t| self.tcx.assoc_item(t, urc_span::sym::deref_mut, true));
            (dm.unwrap_or(method), Mutability::Mut)
        } else {
            (method, Mutability::Not)
        };
        let self_ty = args.ty(0);
        let r = self.temp(Ty::reference(self_ty, m), span);
        self.assign(block, Place::local(r), Rvalue::Ref(m, place), span);
        let out = self.temp(Ty::reference(target, m), span);
        let next = self.new_block();
        let func = Operand::constant(Ty::fn_def(method, args), ConstValue::ZeroSized);
        self.terminate(
            block,
            TerminatorKind::Call {
                func,
                args: vec![Operand::Move(Place::local(r))],
                destination: Place::local(out),
                target: Some(next),
            },
            span,
        );
        (next, Place::local(out).deref())
    }

    // ---------------------------------------------------------------------------------------
    // Without adjustments

    fn as_val_unadjusted(
        &mut self,
        block: BasicBlock,
        e: ExprId,
        mutable: bool,
    ) -> (BasicBlock, Val) {
        let span = self.span_of(e);
        let ty = self.expr_ty(e);
        if self.promoted_bases.contains(&e) {
            let reference = Ty::reference(ty, Mutability::Not);
            let t = self.temp(reference, span);
            let whole = Operand::constant(reference, ConstValue::Expr(self.body_id, e, None));
            self.assign(block, Place::local(t), Rvalue::Use(whole), span);
            return (block, Val::Place(Place::local(t).deref()));
        }
        match &self.hir.expr(e).kind {
            ExprKind::ConstBlock(inner) => (
                block,
                Val::Op(Operand::constant(
                    ty,
                    ConstValue::Expr(self.body_id, *inner, None),
                )),
            ),
            ExprKind::Path(hir::QPath::Resolved(None, p)) if matches!(p.res, Res::Local(_)) => {
                let Res::Local(l) = p.res else { unreachable!() };
                (block, Val::Place(self.var_place(hir::LocalId(l))))
            }
            ExprKind::Path(hir::QPath::Resolved(None, p))
                if matches!(p.res, Res::Def(DefKind::Static { .. }, _)) =>
            {
                let Res::Def(DefKind::Static { mutable: m }, d) = p.res else {
                    unreachable!()
                };
                let mutbl = if m { Mutability::Mut } else { Mutability::Not };
                let ptr_ty = Ty::ptr(ty, mutbl);
                let t = self.temp(ptr_ty, span);
                self.assign(
                    block,
                    Place::local(t),
                    Rvalue::Use(Operand::constant(ptr_ty, ConstValue::StaticRef(d))),
                    span,
                );
                (block, Val::Place(Place::local(t).deref()))
            }
            ExprKind::Field(base, _) => {
                let idx = self.tr.field_indices.get(&e).copied().unwrap_or(0) as u32;
                let (b, p) = self.as_place(block, *base, mutable);
                (b, Val::Place(p.field(idx, ty)))
            }
            ExprKind::Index(base, idx, brackets) => {
                if let Some(callee) = self.tr.overloaded.get(&e).copied() {
                    // `*Index::index(&base, idx)` / `*IndexMut::index_mut(&mut base, idx)`.
                    if !mutable && !self.tr.adjustments.contains_key(base) {
                        // `&[1, 2][..]` borrows from a promoted constant as well.
                        let whole = match self.promotable(*base, false) {
                            true => Some(*base),
                            false => self.promotable_base(*base),
                        };
                        self.promoted_bases.extend(whole);
                    }
                    let (b, p) = self.as_place(block, *base, mutable);
                    let (method, m) = if mutable && self.has_mutable("index_mut", callee.args) {
                        let im = self
                            .tcx
                            .lang_item("index_mut")
                            .and_then(|t| self.tcx.assoc_item(t, urc_span::sym::index_mut, true));
                        (im.unwrap_or(callee.def), Mutability::Mut)
                    } else {
                        (callee.def, Mutability::Not)
                    };
                    let base_ty = callee.args.ty(0);
                    let r = self.temp(Ty::reference(base_ty, m), span);
                    // The index is computed while what it's for is borrowed already.
                    self.assign(b, Place::local(r), Rvalue::Ref(m, p), span);
                    self.note_borrow(b);
                    let (b, i) = self.as_operand(b, *idx);
                    let out = self.temp(Ty::reference(ty, m), span);
                    let next = self.new_block();
                    let func =
                        Operand::constant(Ty::fn_def(method, callee.args), ConstValue::ZeroSized);
                    self.terminate(
                        b,
                        TerminatorKind::Call {
                            func,
                            args: vec![Operand::Move(Place::local(r)), i],
                            destination: Place::local(out),
                            target: Some(next),
                        },
                        *brackets,
                    );
                    return (next, Val::Place(Place::local(out).deref()));
                }
                let (b, p) = self.as_place(block, *base, mutable);
                let (b, i) = self.as_local_operand(b, *idx);
                let b = self.bounds_check(b, &p, i, span);
                (b, Val::Place(p.project(PlaceElem::Index(i))))
            }
            ExprKind::Unary(hir::UnOp::Deref, x) => {
                if let Some(callee) = self.tr.overloaded.get(&e).copied() {
                    let (b, p) = self.as_place(block, *x, mutable);
                    let (b, p) =
                        self.overloaded_deref(b, p, callee.def, callee.args, mutable, ty, span);
                    return (b, Val::Place(p));
                }
                let xt = self.expr_ty_adjusted(*x);
                let written = mutable && matches!(xt.kind(), TyKind::Ref(_, Mutability::Mut));
                let (b, p) = if written || matches!(xt.kind(), TyKind::Adt(..)) {
                    // `*b` on a `Box`: a built-in deref of its pointer. And what `**x` writes
                    // through can take a `deref_mut` of `x` to get to.
                    self.as_place(block, *x, mutable)
                } else {
                    let (b, op) = self.as_operand(block, *x);
                    match op {
                        Operand::Copy(p) | Operand::Move(p) => (b, p),
                        Operand::Constant(c) => {
                            let t = self.temp(c.ty, span);
                            self.assign(
                                b,
                                Place::local(t),
                                Rvalue::Use(Operand::Constant(c)),
                                span,
                            );
                            (b, Place::local(t))
                        }
                    }
                };
                (b, Val::Place(p.deref()))
            }
            ExprKind::Lit(l) => (block, Val::Op(self.lit_operand(l, ty))),
            ExprKind::Path(q) => {
                if let Some(op) = self.path_operand(e, q, ty) {
                    return (block, Val::Op(op));
                }
                let (b, place) = self.value_temp(block, e, ty);
                (b, Val::Place(place))
            }
            _ => {
                let (b, place) = self.value_temp(block, e, ty);
                (b, Val::Place(place))
            }
        }
    }

    /// `index < len`, or a panic.
    fn bounds_check(
        &mut self,
        block: BasicBlock,
        base: &Place,
        index: Local,
        span: Span,
    ) -> BasicBlock {
        let len = self.temp(Ty::USIZE, span);
        self.assign(block, Place::local(len), Rvalue::Len(base.clone()), span);
        let ok = self.temp(Ty::BOOL, span);
        self.assign(
            block,
            Place::local(ok),
            Rvalue::BinaryOp(
                BinOp::Lt,
                Operand::Copy(Place::local(index)),
                Operand::Copy(Place::local(len)),
            ),
            span,
        );
        let next = self.new_block();
        self.terminate(
            block,
            TerminatorKind::Assert {
                cond: Operand::Move(Place::local(ok)),
                expected: true,
                msg: AssertKind::BoundsCheck {
                    len: Operand::Copy(Place::local(len)),
                    index: Operand::Copy(Place::local(index)),
                },
                target: next,
            },
            span,
        );
        next
    }

    pub(crate) fn lit_operand(&self, l: &hir::Lit, ty: Ty) -> Operand {
        let ty = self.norm(ty);
        let kind = match l.kind {
            LitKind::Integer if !ty.is_float() => {
                ConstValue::Scalar(urc_ty::consteval::parse_int_lit(l.symbol.as_str()).unwrap_or(0))
            }
            LitKind::Integer | LitKind::Float => {
                let bits = urc_ty::consteval::parse_float_lit(l.symbol.as_str(), ty)
                    .unwrap_or_else(|| {
                        self.emit(
                            urc_span::Diag::error(format!(
                                "unsupported or invalid floating-point literal of type `{ty}`"
                            ))
                            .span(l.span, "cannot lower this floating-point literal"),
                        );
                        0
                    });
                ConstValue::Scalar(bits)
            }
            LitKind::Bool => ConstValue::Scalar((l.symbol == urc_span::kw::True) as u128),
            LitKind::Char | LitKind::Byte => ConstValue::Scalar(
                urc_ty::consteval::parse_char_lit(l.symbol.as_str()).unwrap_or(0) as u128,
            ),
            LitKind::Str | LitKind::StrRaw(_) => {
                let s = if matches!(l.kind, LitKind::StrRaw(_)) {
                    l.symbol.as_str().to_string()
                } else {
                    unescape(l.symbol.as_str())
                };
                ConstValue::Bytes(Arc::from(s.into_bytes()))
            }
            LitKind::ByteStr | LitKind::ByteStrRaw(_) => {
                let bytes = if matches!(l.kind, LitKind::ByteStrRaw(_)) {
                    l.symbol.as_str().as_bytes().to_vec()
                } else {
                    unescape_bytes(l.symbol.as_str())
                };
                ConstValue::Bytes(Arc::from(bytes))
            }
            LitKind::CStr | LitKind::CStrRaw(_) => {
                let mut bytes = if matches!(l.kind, LitKind::CStrRaw(_)) {
                    l.symbol.as_str().as_bytes().to_vec()
                } else {
                    unescape_bytes(l.symbol.as_str())
                };
                bytes.push(0);
                ConstValue::Bytes(Arc::from(bytes))
            }
            LitKind::Err => ConstValue::Scalar(0),
        };
        Operand::constant(ty, kind)
    }

    /// Paths that are constants: function items, unit structs and variants, constants.
    pub(super) fn path_operand(&mut self, e: ExprId, q: &hir::QPath, ty: Ty) -> Option<Operand> {
        let ty = self.norm(ty);
        match *ty.kind() {
            TyKind::FnDef(..) => return Some(Operand::constant(ty, ConstValue::ZeroSized)),
            _ => {}
        }
        let res = match q {
            hir::QPath::Resolved(_, p) => p.res,
            hir::QPath::TypeRelative(..) => match self.tr.type_dependent.get(&e) {
                Some(c) => Res::Def(self.tcx.hir.def_kind(c.def), c.def),
                None => return None,
            },
            hir::QPath::LangItem(name, _) => {
                let d = *self.tcx.lang_items().get(name)?;
                Res::Def(self.tcx.hir.def_kind(d), d)
            }
        };
        let args = self
            .tr
            .node_args
            .get(&e)
            .copied()
            .or_else(|| self.tr.type_dependent.get(&e).map(|c| c.args))
            .unwrap_or(Args::EMPTY);
        match res {
            Res::Def(DefKind::Const | DefKind::AssocConst, d) => {
                Some(Operand::constant(ty, ConstValue::Item(d, args)))
            }
            Res::ConstParam { index, owner } => {
                let name = self
                    .tcx
                    .all_params(owner)
                    .iter()
                    .find(|p| p.index == index)
                    .map_or(urc_span::kw::Empty, |p| p.name);
                Some(Operand::constant(
                    ty,
                    ConstValue::Unevaluated(Const::new(ty, ConstKind::Param(index, name))),
                ))
            }
            _ => None,
        }
    }

    // ---------------------------------------------------------------------------------------
    // Into a place

    pub(crate) fn expr_into_unadjusted(
        &mut self,
        dest: Place,
        block: BasicBlock,
        e: ExprId,
    ) -> BasicBlock {
        let span = self.span_of(e);
        let ty = self.expr_ty(e);
        let hir = self.hir;
        let expr = &hir.expr(e).kind;
        match expr {
            ExprKind::Lit(_)
            | ExprKind::Field(..)
            | ExprKind::Index(..)
            | ExprKind::Unary(hir::UnOp::Deref, _) => {
                let (b, v) = self.as_val_unadjusted(block, e, false);
                let op = self.val_to_operand(v, ty);
                self.assign(b, dest, Rvalue::Use(op), span);
                b
            }
            ExprKind::Path(q) => {
                if let Some(op) = self.path_operand(e, q, ty) {
                    self.assign(block, dest, Rvalue::Use(op), span);
                    return block;
                }
                self.path_into(dest, block, e, q, ty, span)
            }
            ExprKind::Call(f, args) => self.call_into(dest, block, e, *f, args, span),
            ExprKind::MethodCall {
                receiver,
                args,
                segment,
            } => {
                let Some(callee) = self.tr.type_dependent.get(&e).copied() else {
                    self.terminate(block, TerminatorKind::Unreachable, span);
                    return self.new_block();
                };
                let outer = self.enter_operands();
                let inputs: Vec<_> = std::iter::once(*receiver)
                    .chain(args.iter().copied())
                    .collect();
                let (b, ops) = self.operands(block, &inputs, None);
                if let Some(facts) = &mut self.facts {
                    facts.calls.insert(b, span);
                    facts.callees.insert(b, Callee::Method(segment));
                }
                let end = self.emit_call(
                    b,
                    dest,
                    Operand::constant(Ty::fn_def(callee.def, callee.args), ConstValue::ZeroSized),
                    ops,
                    segment.ident.span,
                );
                self.leave_scope(end, outer, span);
                end
            }
            ExprKind::Binary(op, l, r) => self.binary_into(dest, block, e, *op, *l, *r, ty, span),
            ExprKind::Unary(op, x) => {
                // A signed minimum literal is one value (`-128i8`), not a
                // checked negation of an already truncated `128i8` operand.
                if *op == hir::UnOp::Neg
                    && ty.is_signed()
                    && let ExprKind::Lit(literal) = &self.hir.expr(*x).kind
                    && literal.kind == LitKind::Integer
                    && let Some(value) = urc_ty::consteval::parse_int_lit(literal.symbol.as_str())
                {
                    let width = urc_ty::consteval::int_bits(ty, self.tcx.pointer_width);
                    if value > 1u128 << (width - 1) {
                        self.emit(
                            urc_span::Diag::error(format!(
                                "negative integer literal is out of range for `{ty}`"
                            ))
                            .span(span, ""),
                        );
                        self.terminate(block, TerminatorKind::Unreachable, span);
                        return self.new_block();
                    }
                    let bits = value.wrapping_neg() & (u128::MAX >> (128 - width));
                    self.assign(
                        block,
                        dest,
                        Rvalue::Use(Operand::constant(ty, ConstValue::Scalar(bits))),
                        span,
                    );
                    return block;
                }
                if let Some(callee) = self.tr.overloaded.get(&e).copied() {
                    let (b, o) = self.as_operand(block, *x);
                    return self.emit_call(
                        b,
                        dest,
                        Operand::constant(
                            Ty::fn_def(callee.def, callee.args),
                            ConstValue::ZeroSized,
                        ),
                        vec![o],
                        span,
                    );
                }
                let (mut b, o) = self.as_operand(block, *x);
                let mop = match op {
                    hir::UnOp::Neg => UnOp::Neg,
                    _ => UnOp::Not,
                };
                if mop == UnOp::Neg && self.overflow_checks && ty.is_signed() {
                    // `-MIN` overflows.
                    let min = int_min(ty, self.tcx.pointer_width);
                    let ok = self.temp(Ty::BOOL, span);
                    self.assign(
                        b,
                        Place::local(ok),
                        Rvalue::BinaryOp(
                            BinOp::Ne,
                            o.clone(),
                            Operand::constant(ty, ConstValue::Scalar(min)),
                        ),
                        span,
                    );
                    let next = self.new_block();
                    self.terminate(
                        b,
                        TerminatorKind::Assert {
                            cond: Operand::Move(Place::local(ok)),
                            expected: true,
                            msg: AssertKind::OverflowNeg,
                            target: next,
                        },
                        span,
                    );
                    b = next;
                }
                self.assign(b, dest, Rvalue::UnaryOp(mop, o), span);
                b
            }
            ExprKind::Cast(x, written) => {
                let to = self.norm(ty);
                let from = self.expr_ty_adjusted(*x);
                let (b, o) = self.as_operand(block, *x);
                let kind = cast_kind(self, from, to);
                match kind {
                    Some(k) => self.assign(b, dest, Rvalue::Cast(k, o, to), span),
                    None => self.assign(b, dest, Rvalue::Use(o), span),
                }
                self.note_value(b, Written::Ty(written));
                b
            }
            ExprKind::Type(x, _) => self.expr_into(dest, block, *x),
            ExprKind::ConstBlock(x) => {
                self.assign(
                    block,
                    dest,
                    Rvalue::Use(Operand::constant(
                        ty,
                        ConstValue::Expr(self.body_id, *x, None),
                    )),
                    span,
                );
                block
            }
            ExprKind::AddrOf(kind, m, x) => {
                if *m == Mutability::Not
                    && !matches!(kind, BorrowKind::Raw)
                    && self.promotable(*x, true)
                {
                    // A borrow of an immutable constant aggregate can outlive this
                    // frame. Materialize its allocation in the constant pool,
                    // rather than borrowing a temporary copy on the stack.
                    // What can overflow must still panic here.
                    let mut block = block;
                    if self.overflow_checks && self.may_overflow(*x) {
                        let value = self.temp(self.expr_ty_adjusted(*x), span);
                        block = self.expr_into(Place::local(value), block, *x);
                    }
                    self.assign(
                        block,
                        dest,
                        Rvalue::Use(Operand::constant(
                            ty,
                            ConstValue::Expr(self.body_id, e, None),
                        )),
                        span,
                    );
                    return block;
                }
                if *m == Mutability::Not
                    && !matches!(kind, BorrowKind::Raw)
                    && !self.tr.adjustments.contains_key(x)
                    && let Some(base) = self.promotable_base(*x)
                {
                    self.promoted_bases.push(base);
                }
                let (b, p) = self.as_place(block, *x, *m == Mutability::Mut);
                let rv = match kind {
                    BorrowKind::Raw => Rvalue::RawPtr(*m, p),
                    _ => Rvalue::Ref(*m, p),
                };
                self.assign(b, dest, rv, span);
                self.note_borrow(b);
                b
            }
            ExprKind::Tuple(es) => {
                let outer = self.enter_operands();
                let (b, ops) = self.operands(block, es, None);
                self.assign(b, dest, Rvalue::Aggregate(AggregateKind::Tuple, ops), span);
                self.leave_scope(b, outer, span);
                b
            }
            ExprKind::Array(es) => {
                let elem = match *self.norm(ty).kind() {
                    TyKind::Array(t, _) => t,
                    _ => Ty::ERROR,
                };
                let outer = self.enter_operands();
                let (b, ops) = self.operands(block, es, None);
                self.assign(
                    b,
                    dest,
                    Rvalue::Aggregate(AggregateKind::Array(elem), ops),
                    span,
                );
                self.leave_scope(b, outer, span);
                b
            }
            ExprKind::Repeat(x, _) => {
                let len = match *self.norm(ty).kind() {
                    TyKind::Array(_, n) => n,
                    _ => Const::from_usize(0),
                };
                let (mut b, o) = self.as_operand(block, *x);
                // `[value; 0]` takes the value and drops it. A constant isn't even made.
                if len.try_to_usize() == Some(0)
                    && let Operand::Move(place) = &o
                {
                    let next = self.new_block();
                    self.terminate(
                        b,
                        TerminatorKind::Drop {
                            place: place.clone(),
                            target: next,
                            shallow: false,
                        },
                        span,
                    );
                    let none = Rvalue::Aggregate(AggregateKind::Array(ty), Vec::new());
                    b = next;
                    self.assign(b, dest, none, span);
                    return b;
                }
                self.assign(b, dest, Rvalue::Repeat(o, len), span);
                b
            }
            ExprKind::Struct { path, fields, tail } => {
                self.struct_into(dest, block, e, (path, fields, tail), ty, span)
            }
            ExprKind::If { cond, then, els } => {
                let then_block = self.new_block();
                let else_block = self.new_block();
                // The variables of `if let` are gone in the `else` branch, and since the
                // 2024 edition the condition's temporaries are too.
                let outer = if self.drops_temporaries_early(span) {
                    self.enter_scope(true)
                } else {
                    self.enter_variable_scope()
                };
                self.test_cond(block, *cond, then_block, else_block);
                self.end_scopes(else_block, self.scopes.len() - 1, span);
                let join = self.new_block();
                let t_end = self.terminating_into(dest.clone(), then_block, *then);
                self.leave_scope(t_end, outer, span);
                self.goto(t_end, join, span);
                let e_end = match els {
                    Some(x) => self.terminating_into(dest, else_block, *x),
                    None => else_block,
                };
                self.goto(e_end, join, span);
                join
            }
            // The temporaries of a `for` are gone after it, also where it's a block's value.
            ExprKind::Match {
                scrutinee,
                arms,
                source: urc_hir::MatchSource::ForLoop,
            } if arms.len() == 1 => {
                let outer = self.enter_scope(false);
                let end = self.match_into(dest, block, *scrutinee, arms, span);
                self.leave_scope(end, outer, span);
                end
            }
            ExprKind::Match {
                scrutinee, arms, ..
            } => self.match_into(dest, block, *scrutinee, arms, span),
            ExprKind::Loop { body, id, .. } => {
                let head = self.new_block();
                let exit = self.new_block();
                self.goto(block, head, span);
                self.loops.insert(
                    *id,
                    LoopScope {
                        break_block: exit,
                        continue_block: head,
                        dest: dest.clone(),
                        scope_depth: self.scopes.len(),
                    },
                );
                let tmp = self.temp(Ty::UNIT, span);
                let outer = self.enter_scope(false);
                let end = self.block_into(Place::local(tmp), head, body);
                self.leave_scope(end, outer, span);
                self.goto(end, head, span);
                self.loops.remove(id);
                exit
            }
            ExprKind::Block(blk, label) => {
                let Some(id) = label else {
                    return self.block_into(dest, block, blk);
                };
                let exit = self.new_block();
                self.loops.insert(
                    *id,
                    LoopScope {
                        break_block: exit,
                        continue_block: exit,
                        dest: dest.clone(),
                        scope_depth: self.scopes.len(),
                    },
                );
                let end = self.block_into(dest, block, blk);
                self.goto(end, exit, span);
                self.loops.remove(id);
                exit
            }
            ExprKind::Let { pat, init } => {
                // A `let` as a value: whether it matched.
                let yes = self.new_block();
                let no = self.new_block();
                let join = self.new_block();
                let (b, place) = self.matched_place(block, *init, &[*pat]);
                self.test_and_bind(b, *pat, place, yes, no);
                self.assign(
                    yes,
                    dest.clone(),
                    Rvalue::Use(Operand::constant(Ty::BOOL, ConstValue::Scalar(1))),
                    span,
                );
                self.goto(yes, join, span);
                self.assign(
                    no,
                    dest,
                    Rvalue::Use(Operand::constant(Ty::BOOL, ConstValue::Scalar(0))),
                    span,
                );
                self.goto(no, join, span);
                join
            }
            ExprKind::Assign(l, r) => {
                let outer = self.enter_operands();
                let (b, mut ops) = self.operands(block, &[*r], Some(*l));
                let o = ops.remove(0);
                let (b, p) = self.as_place(b, *l, true);
                let borrowed = self.async_borrowed_assignment(&p);
                let replaced = self.coroutine.is_some() && !self.is_copy(self.expr_ty(*l));
                let (b, o) = if borrowed || replaced {
                    // Preserve the replacement before destroying the old value.
                    // Emitting this Drop at the source assignment keeps it out
                    // of generated frame-slot initialization and flag writes.
                    let replacement = self.temp(self.expr_ty_adjusted(*r), span);
                    self.assign(b, Place::local(replacement), Rvalue::Use(o), span);
                    let next = self.new_block();
                    let kind = match &mut self.coroutine {
                        // What the coroutine has itself may have moved away.
                        Some(coroutine) if !borrowed => {
                            coroutine.replaced.push(b);
                            TerminatorKind::Goto(next)
                        }
                        _ => TerminatorKind::Drop {
                            place: p.clone(),
                            target: next,
                            shallow: false,
                        },
                    };
                    self.terminate(b, kind, span);
                    (next, Operand::Move(Place::local(replacement)))
                } else {
                    (b, o)
                };
                self.assign(b, p, Rvalue::Use(o), span);
                self.note_assign(b, *l);
                self.assign(b, dest, Rvalue::Use(Operand::unit()), span);
                self.leave_scope(b, outer, span);
                b
            }
            ExprKind::AssignOp(op, l, r) => {
                if let Some(callee) = self.tr.overloaded.get(&e).copied() {
                    // `AddAssign::add_assign(&mut l, r)`
                    let (b, p) = self.as_place(block, *l, true);
                    let lt = self.expr_ty_adjusted(*l);
                    let rf = self.temp(Ty::reference(lt, Mutability::Mut), span);
                    self.assign(b, Place::local(rf), Rvalue::Ref(Mutability::Mut, p), span);
                    let (b, o) = self.as_operand(b, *r);
                    return self.emit_call(
                        b,
                        dest,
                        Operand::constant(
                            Ty::fn_def(callee.def, callee.args),
                            ConstValue::ZeroSized,
                        ),
                        vec![Operand::Move(Place::local(rf)), o],
                        span,
                    );
                }
                // Primitives: the right side first.
                let outer = self.enter_operands();
                let (b, mut ops) = self.operands(block, &[*r], Some(*l));
                let o = ops.remove(0);
                let (b, p) = self.as_place(b, *l, true);
                let lt = self.expr_ty_adjusted(*l);
                let b = self.arith_into(
                    p.clone(),
                    b,
                    BinOp::from_hir(*op),
                    Operand::Copy(p),
                    o,
                    lt,
                    span,
                );
                self.note_assign(b, *l);
                self.assign(b, dest, Rvalue::Use(Operand::unit()), span);
                self.leave_scope(b, outer, span);
                b
            }
            ExprKind::Break { target, value } => {
                let Some(target) = target else {
                    self.terminate(block, TerminatorKind::Unreachable, span);
                    return self.new_block();
                };
                let Some(scope) = self.loops.get(target) else {
                    self.terminate(block, TerminatorKind::Unreachable, span);
                    return self.new_block();
                };
                let (dest_place, exit, depth) =
                    (scope.dest.clone(), scope.break_block, scope.scope_depth);
                let b = match value {
                    Some(v) => self.expr_into(dest_place, block, *v),
                    None => {
                        self.assign(block, dest_place, Rvalue::Use(Operand::unit()), span);
                        block
                    }
                };
                self.end_scopes(b, depth, span);
                self.goto(b, exit, span);
                self.new_block()
            }
            ExprKind::Continue { target } => {
                if let Some(scope) = target.and_then(|t| self.loops.get(&t)) {
                    let head = scope.continue_block;
                    let depth = scope.scope_depth;
                    self.end_scopes(block, depth, span);
                    self.goto(block, head, span);
                }
                self.new_block()
            }
            ExprKind::Return(v) => {
                let b = match v {
                    _ if self.in_generator() => {
                        let mut end = block;
                        if let Some(v) = v {
                            let unit = self.temp(Ty::UNIT, span);
                            end = self.expr_into(Place::local(unit), block, *v);
                        }
                        self.finish_generator(end, span)
                    }
                    Some(v) => self.expr_into(Place::ret(), block, *v),
                    None => {
                        self.assign(block, Place::ret(), Rvalue::Use(Operand::unit()), span);
                        block
                    }
                };
                self.end_scopes_for_return(b, span);
                self.terminate(b, TerminatorKind::Return, span);
                self.new_block()
            }
            ExprKind::Become(x) => {
                let b = self.expr_into(Place::ret(), block, *x);
                self.end_scopes_for_return(b, span);
                self.terminate(b, TerminatorKind::Return, span);
                self.new_block()
            }
            ExprKind::Closure(id) => {
                let Some(result) = self.tr.closures[id.index()].clone() else {
                    self.terminate(block, TerminatorKind::Unreachable, span);
                    return self.new_block();
                };
                // The by-move version of a coroutine closure: its coroutine owns its captures.
                let by_move =
                    self.closure
                        .filter(|(_, outer)| outer.by_move)
                        .and_then(|(_, outer)| {
                            urc_ty::traits::by_move_coroutine(outer, result.ty, |t| t)
                        });
                let ty = self.norm(by_move.unwrap_or(result.ty));
                let mut ops = Vec::with_capacity(result.upvars.len());
                for up in &result.upvars {
                    let root = self.var_place(up.local);
                    let p = self.capture_place(root, up);
                    if let (Some(facts), TyKind::Adt(def, _)) = (&mut self.facts, up.ty.kind()) {
                        let adt = self.tcx.adt_def(*def);
                        if adt.is_enum() && adt.variants.len() == 1 {
                            facts.captured_enums.insert(p.local);
                        }
                    }
                    let kind = match by_move {
                        Some(_) => up.by_move_kind(),
                        None => up.kind,
                    };
                    ops.push(match kind {
                        urc_ty::typeck::CaptureKind::ByValue => {
                            self.operand_from_place(p, self.norm(up.ty))
                        }
                        urc_ty::typeck::CaptureKind::ByRef(m) => {
                            let t = self.temp(Ty::reference(self.norm(up.ty), m), span);
                            self.assign(block, Place::local(t), Rvalue::Ref(m, p), span);
                            let last = self.blocks[block.index()].stmts.len();
                            if let (Some(facts), Some(last)) =
                                (&mut self.facts, last.checked_sub(1))
                            {
                                facts.captures.insert((block, last));
                            }
                            Operand::Move(Place::local(t))
                        }
                    });
                }
                let (cref, args) = match *ty.kind() {
                    TyKind::Closure(c, a) | TyKind::Coroutine(c, a) => (c, a),
                    _ => (
                        urc_ty::ClosureRef {
                            owner: self.hir.owner,
                            body: self.body_id.0,
                            index: id.0,
                            by_move: false,
                        },
                        Args::EMPTY,
                    ),
                };
                self.assign(
                    block,
                    dest,
                    Rvalue::Aggregate(
                        if matches!(ty.kind(), TyKind::Coroutine(..)) {
                            AggregateKind::Coroutine(cref, args)
                        } else {
                            AggregateKind::Closure(cref, args)
                        },
                        ops,
                    ),
                    span,
                );
                block
            }
            ExprKind::Await(value) => self.await_into(dest, block, *value, span),
            ExprKind::Yield(value) => self.yield_into(dest, block, *value, span),
            ExprKind::FormatArgs(f) => self.format_args_into(dest, block, e, f, span),
            ExprKind::InlineAsm(asm) => self.asm_into(dest, block, asm, span),
            ExprKind::OffsetOf(..) => {
                let Some((container, steps)) = self.tr.offset_of.get(&e).cloned() else {
                    self.terminate(block, TerminatorKind::Unreachable, span);
                    return self.new_block();
                };
                let steps = steps
                    .into_iter()
                    .map(|(v, f, t)| (v, f, self.norm(t)))
                    .collect();
                self.assign(
                    block,
                    dest,
                    Rvalue::OffsetOf(self.norm(container), steps),
                    span,
                );
                block
            }
            ExprKind::Err => {
                self.terminate(block, TerminatorKind::Unreachable, span);
                self.new_block()
            }
        }
    }

    /// The operands of an expression, each with the value it had when its turn came:
    /// evaluating a later one, or `rest` after them, may write to where it is or panic.
    /// The caller enters a scope for them first (`enter_operands`).
    fn operands(
        &mut self,
        mut block: BasicBlock,
        es: &[ExprId],
        rest: Option<ExprId>,
    ) -> (BasicBlock, Vec<Operand>) {
        let last = es.iter().rposition(|&e| !self.is_inert(e));
        let fixed = match rest {
            // The checks of borrows are of when each of them is evaluated.
            _ if self.facts.is_some() => es.len(),
            Some(rest) if !self.is_inert(rest) => es.len(),
            _ => last.unwrap_or(0),
        };
        let mut ops = Vec::with_capacity(es.len());
        for (i, &x) in es.iter().enumerate() {
            let (b, mut o) = self.as_operand(block, x);
            block = b;
            if i < fixed {
                o = self.settled_operand(block, x, o);
            }
            ops.push(o);
        }
        (block, ops)
    }

    /// `operand`, the value of `e`, out of reach of the code that runs before it's used and
    /// owned by the innermost scope.
    fn settled_operand(&mut self, block: BasicBlock, e: ExprId, operand: Operand) -> Operand {
        let ty = self.expr_ty_adjusted(e);
        let scope = self.scopes.len() - 1;
        let temporary = match &operand {
            Operand::Constant(_) => {
                if !crate::layout::LayoutCx::new(self.tcx).needs_drop(ty) {
                    return operand;
                }
                None
            }
            Operand::Copy(place) | Operand::Move(place) => {
                (place.is_local() && !self.reads_place(e)).then_some(place.local)
            }
        };
        if let Some(local) = temporary {
            let owner = self.scopes[..scope]
                .iter()
                .rposition(|locals| locals.contains(&local));
            if let Some(owner) = owner {
                self.scopes[owner].retain(|&l| l != local);
                self.scopes[scope].push(local);
            }
            return operand;
        }
        let span = self.span_of(e);
        let local = self.new_local(ty, None, span, true);
        self.scopes[scope].push(local);
        self.assign(block, Place::local(local), Rvalue::Use(operand), span);
        self.operand_from_place(Place::local(local), ty)
    }

    /// Whether the value of `e` is read from a place the program can name, not from a
    /// temporary of its own.
    fn reads_place(&self, e: ExprId) -> bool {
        match self.tr.adjustments.get(&e).and_then(|a| a.last()) {
            Some(last) => matches!(last.kind, Adjust::Deref(_)),
            None => matches!(
                self.hir.expr(e).kind,
                ExprKind::Path(_)
                    | ExprKind::Field(..)
                    | ExprKind::Index(..)
                    | ExprKind::Unary(hir::UnOp::Deref, _)
            ),
        }
    }

    /// Whether evaluating `e` can neither write to memory nor panic.
    fn is_inert(&self, e: ExprId) -> bool {
        let overloaded = self.tr.adjustments.get(&e).is_some_and(|adjustments| {
            adjustments
                .iter()
                .any(|a| matches!(a.kind, Adjust::Deref(Some(_))))
        });
        !overloaded
            && match self.hir.expr(e).kind {
                ExprKind::Lit(_) | ExprKind::Path(_) => true,
                ExprKind::Field(x, _) | ExprKind::AddrOf(_, _, x) => self.is_inert(x),
                _ => false,
            }
    }

    fn path_into(
        &mut self,
        dest: Place,
        block: BasicBlock,
        e: ExprId,
        q: &hir::QPath,
        ty: Ty,
        span: Span,
    ) -> BasicBlock {
        let res = match q {
            hir::QPath::Resolved(_, p) => p.res,
            hir::QPath::TypeRelative(..) => self
                .tr
                .type_dependent
                .get(&e)
                .map_or(Res::Err, |c| Res::Def(self.tcx.hir.def_kind(c.def), c.def)),
            hir::QPath::LangItem(name, _) => self
                .tcx
                .lang_items()
                .get(name)
                .map_or(Res::Err, |&d| Res::Def(self.tcx.hir.def_kind(d), d)),
        };
        let ty = self.norm(ty);
        match res {
            // Unit structs and variants.
            Res::Def(DefKind::Ctor(_, urc_hir::CtorKind::Const), _)
            | Res::Def(DefKind::Variant | DefKind::Struct, _)
            | Res::SelfCtor(_) => {
                if let TyKind::Adt(adt, args) = *ty.kind() {
                    let def = res.def_id().unwrap_or(adt);
                    let adt_def = self.tcx.adt_def(adt);
                    let v = adt_def.variant_index(def).unwrap_or(0) as u32;
                    self.assign(
                        block,
                        dest,
                        Rvalue::Aggregate(AggregateKind::Adt(adt, v, args, None), Vec::new()),
                        span,
                    );
                }
                block
            }
            _ => {
                let (b, v) = self.as_val_unadjusted(block, e, false);
                let op = self.val_to_operand(v, ty);
                self.assign(b, dest, Rvalue::Use(op), span);
                b
            }
        }
    }

    pub(crate) fn emit_call(
        &mut self,
        block: BasicBlock,
        dest: Place,
        func: Operand,
        args: Vec<Operand>,
        span: Span,
    ) -> BasicBlock {
        let next = self.new_block();
        self.terminate(
            block,
            TerminatorKind::Call {
                func,
                args,
                destination: dest,
                target: Some(next),
            },
            span,
        );
        next
    }

    fn call_into(
        &mut self,
        dest: Place,
        block: BasicBlock,
        e: ExprId,
        f: ExprId,
        args: &[ExprId],
        span: Span,
    ) -> BasicBlock {
        // Overloaded: `Fn::call(&f, (args…))`.
        let outer = self.enter_operands();
        if let Some(callee) = self.tr.overloaded.get(&e).copied() {
            let inputs: Vec<_> = std::iter::once(f).chain(args.iter().copied()).collect();
            let (b, mut ops) = self.operands(block, &inputs, None);
            let fo = ops.remove(0);
            let tuple_ty = callee.args.ty(1);
            let t = self.temp(tuple_ty, span);
            self.assign(
                b,
                Place::local(t),
                Rvalue::Aggregate(AggregateKind::Tuple, ops),
                span,
            );
            let end = self.emit_call(
                b,
                dest,
                Operand::constant(Ty::fn_def(callee.def, callee.args), ConstValue::ZeroSized),
                vec![fo, Operand::Move(Place::local(t))],
                span,
            );
            self.leave_scope(end, outer, span);
            return end;
        }
        let callee_ty = self.expr_ty_adjusted(f);
        // Constructors build the value directly.
        if let TyKind::FnDef(d, cargs) = *callee_ty.kind()
            && matches!(self.tcx.hir.def_kind(d), DefKind::Struct | DefKind::Variant)
        {
            let (b, ops) = self.operands(block, args, None);
            let (adt, v) = match self.tcx.hir.def_kind(d) {
                DefKind::Variant => {
                    let adt = self.tcx.hir.parent(d).unwrap();
                    (
                        adt,
                        self.tcx.adt_def(adt).variant_index(d).unwrap_or(0) as u32,
                    )
                }
                _ => (d, 0),
            };
            self.assign(
                b,
                dest,
                Rvalue::Aggregate(AggregateKind::Adt(adt, v, cargs, None), ops),
                span,
            );
            let hir = self.hir;
            if let ExprKind::Path(path) = &hir.expr(f).kind {
                self.note_value(b, Written::Path(path));
            }
            self.leave_scope(b, outer, span);
            return b;
        }
        let (b, mut fo) = self.as_operand(block, f);
        if !matches!(callee_ty.kind(), TyKind::FnDef(..) | TyKind::Closure(..))
            && (self.facts.is_some() || !args.iter().all(|&a| self.is_inert(a)))
        {
            fo = self.settled_operand(b, f, fo);
        }
        let mut ops = Vec::with_capacity(args.len() + 1);
        // A closure called directly: its environment goes first.
        let mut func = fo.clone();
        if let TyKind::Closure(c, cargs) = *callee_ty.kind()
            && self.call_consumes(c, cargs)
        {
            func = Operand::constant(
                crate::shim::by_move_closure(c, cargs),
                ConstValue::ZeroSized,
            );
            ops.push(fo);
        } else if let TyKind::Closure(c, _) = *callee_ty.kind() {
            // Only the environment argument uses the closure's value.
            func = Operand::constant(callee_ty, ConstValue::ZeroSized);
            let kind = self.tcx.typeck(urc_hir::BodyId(c.body)).closures[c.index as usize]
                .as_ref()
                .map(|r| r.kind);
            let env = match (kind, &fo) {
                (Some(urc_ty::collect::ClosureKind::FnOnce), _) => fo.clone(),
                (k, Operand::Copy(p) | Operand::Move(p)) => {
                    let m = if k == Some(urc_ty::collect::ClosureKind::FnMut) {
                        Mutability::Mut
                    } else {
                        Mutability::Not
                    };
                    let t = self.temp(Ty::reference(callee_ty, m), span);
                    self.assign(b, Place::local(t), Rvalue::Ref(m, p.clone()), span);
                    Operand::Move(Place::local(t))
                }
                (_, o) => o.clone(),
            };
            ops.push(env);
        }
        let legacy_indices = match *callee_ty.kind() {
            TyKind::FnDef(def, _) if args.len() != self.tcx.fn_sig(def).inputs().len() => self
                .tcx
                .hir
                .get_item(def)
                .and_then(|item| item.attrs.legacy_const_generics.as_deref()),
            _ => None,
        };
        let passed: Vec<_> = args
            .iter()
            .enumerate()
            .filter(|(i, _)| !legacy_indices.is_some_and(|indices| indices.contains(i)))
            .map(|(_, &a)| a)
            .collect();
        let (b, values) = self.operands(b, &passed, None);
        ops.extend(values);
        let hir = self.hir;
        if let (Some(facts), ExprKind::Path(path)) = (&mut self.facts, &hir.expr(f).kind) {
            facts.callees.insert(b, Callee::Path(path));
        }
        let end = self.emit_call(b, dest, func, ops, span);
        self.leave_scope(end, outer, span);
        end
    }

    /// Whether calling a closure goes through its by-move version: a generator closure
    /// that lends its environment is only `FnOnce`.
    fn call_consumes(&self, c: urc_ty::ClosureRef, args: Args) -> bool {
        urc_ty::traits::closure_sig_from_args(args)
            .and_then(|sig| urc_ty::traits::by_move_coroutine(c, sig.output(), |t| t))
            .is_some_and(|coroutine| {
                matches!(*coroutine.kind(), TyKind::Coroutine(inner, _)
                    if self.tcx.coroutine_kind(inner) == hir::ClosureKind::Gen)
            })
    }

    #[allow(clippy::too_many_arguments)]
    fn binary_into(
        &mut self,
        dest: Place,
        block: BasicBlock,
        e: ExprId,
        op: BinOpKind,
        l: ExprId,
        r: ExprId,
        ty: Ty,
        span: Span,
    ) -> BasicBlock {
        match op {
            BinOpKind::And | BinOpKind::Or => {
                let yes = self.new_block();
                let no = self.new_block();
                let join = self.new_block();
                self.test_cond(block, e, yes, no);
                self.assign(
                    yes,
                    dest.clone(),
                    Rvalue::Use(Operand::constant(Ty::BOOL, ConstValue::Scalar(1))),
                    span,
                );
                self.assign(
                    no,
                    dest,
                    Rvalue::Use(Operand::constant(Ty::BOOL, ConstValue::Scalar(0))),
                    span,
                );
                self.goto(yes, join, span);
                self.goto(no, join, span);
                return join;
            }
            _ => {}
        }
        if let Some(callee) = self.tr.overloaded.get(&e).copied() {
            let func =
                Operand::constant(Ty::fn_def(callee.def, callee.args), ConstValue::ZeroSized);
            if op.is_comparison() {
                let (b, lo) = self.as_operand(block, l);
                let (b, ro) = self.as_operand(b, r);
                // `PartialEq::eq(&a, &b)`; `!=` is `ne`.
                let (b, la) = self.ref_of(b, lo, callee.args.ty(0), span);
                let (b, ra) = self.ref_of(b, ro, callee.args.ty(1), span);
                return self.emit_call(b, dest, func, vec![la, ra], span);
            }
            let outer = self.enter_operands();
            let (b, ops) = self.operands(block, &[l, r], None);
            let end = self.emit_call(b, dest, func, ops, span);
            self.leave_scope(end, outer, span);
            return end;
        }
        let outer = self.enter_operands();
        let (b, ops) = self.operands(block, &[l, r], None);
        let [lo, ro] = <[Operand; 2]>::try_from(ops).unwrap();
        let lt = self.expr_ty_adjusted(l);
        let _ = ty;
        let end = self.arith_into(dest, b, BinOp::from_hir(op), lo, ro, lt, span);
        self.leave_scope(end, outer, span);
        end
    }

    fn ref_of(
        &mut self,
        block: BasicBlock,
        o: Operand,
        ty: Ty,
        span: Span,
    ) -> (BasicBlock, Operand) {
        let p = match o {
            Operand::Copy(p) | Operand::Move(p) => p,
            Operand::Constant(c) => {
                let t = self.temp(ty, span);
                self.assign(
                    block,
                    Place::local(t),
                    Rvalue::Use(Operand::Constant(c)),
                    span,
                );
                Place::local(t)
            }
        };
        let r = self.temp(Ty::reference(ty, Mutability::Not), span);
        self.assign(
            block,
            Place::local(r),
            Rvalue::Ref(Mutability::Not, p),
            span,
        );
        (block, Operand::Move(Place::local(r)))
    }

    /// A primitive binary operation, with overflow and division checks as configured.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn arith_into(
        &mut self,
        dest: Place,
        block: BasicBlock,
        op: BinOp,
        l: Operand,
        r: Operand,
        lt: Ty,
        span: Span,
    ) -> BasicBlock {
        let mut b = block;
        let int = lt.is_integral();
        if int && matches!(op, BinOp::Div | BinOp::Rem) {
            // Division by zero always panics; `MIN / -1` overflows.
            let is_zero = self.temp(Ty::BOOL, span);
            let rt = lt;
            self.assign(
                b,
                Place::local(is_zero),
                Rvalue::BinaryOp(
                    BinOp::Eq,
                    r.clone(),
                    Operand::constant(rt, ConstValue::Scalar(0)),
                ),
                span,
            );
            let next = self.new_block();
            let msg = if op == BinOp::Div {
                AssertKind::DivisionByZero
            } else {
                AssertKind::RemainderByZero
            };
            self.terminate(
                b,
                TerminatorKind::Assert {
                    cond: Operand::Move(Place::local(is_zero)),
                    expected: false,
                    msg,
                    target: next,
                },
                span,
            );
            b = next;
            if lt.is_signed() {
                let min = int_min(lt, self.tcx.pointer_width);
                let all_ones = mask_of(lt, self.tcx.pointer_width);
                let lhs_min = self.temp(Ty::BOOL, span);
                self.assign(
                    b,
                    Place::local(lhs_min),
                    Rvalue::BinaryOp(
                        BinOp::Eq,
                        l.clone(),
                        Operand::constant(lt, ConstValue::Scalar(min)),
                    ),
                    span,
                );
                let rhs_neg1 = self.temp(Ty::BOOL, span);
                self.assign(
                    b,
                    Place::local(rhs_neg1),
                    Rvalue::BinaryOp(
                        BinOp::Eq,
                        r.clone(),
                        Operand::constant(lt, ConstValue::Scalar(all_ones)),
                    ),
                    span,
                );
                let both = self.temp(Ty::BOOL, span);
                self.assign(
                    b,
                    Place::local(both),
                    Rvalue::BinaryOp(
                        BinOp::BitAnd,
                        Operand::Move(Place::local(lhs_min)),
                        Operand::Move(Place::local(rhs_neg1)),
                    ),
                    span,
                );
                let next = self.new_block();
                self.terminate(
                    b,
                    TerminatorKind::Assert {
                        cond: Operand::Move(Place::local(both)),
                        expected: false,
                        msg: AssertKind::Overflow(op),
                        target: next,
                    },
                    span,
                );
                b = next;
            }
        }
        if int
            && self.overflow_checks
            && matches!(
                op,
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Shl | BinOp::Shr
            )
        {
            let pair_ty = Ty::tuple(&[lt, Ty::BOOL]);
            let t = self.temp(pair_ty, span);
            self.assign(b, Place::local(t), Rvalue::CheckedBinaryOp(op, l, r), span);
            let next = self.new_block();
            self.terminate(
                b,
                TerminatorKind::Assert {
                    cond: Operand::Copy(Place::local(t).field(1, Ty::BOOL)),
                    expected: false,
                    msg: AssertKind::Overflow(op),
                    target: next,
                },
                span,
            );
            self.assign(
                next,
                dest,
                Rvalue::Use(Operand::Copy(Place::local(t).field(0, lt))),
                span,
            );
            return next;
        }
        self.assign(b, dest, Rvalue::BinaryOp(op, l, r), span);
        b
    }

    fn struct_into(
        &mut self,
        dest: Place,
        block: BasicBlock,
        e: ExprId,
        (path, fields, tail): (&'h hir::QPath, &[hir::ExprField], &hir::StructTail),
        ty: Ty,
        span: Span,
    ) -> BasicBlock {
        let ty = self.norm(ty);
        let TyKind::Adt(adt, args) = *ty.kind() else {
            return block;
        };
        let adt_def = self.tcx.adt_def(adt);
        let (_, vidx) = self.tr.variant_of_expr(e).unwrap_or((adt, 0));
        let indices = self.tr.struct_fields.get(&e).cloned().unwrap_or_default();
        let variant = &adt_def.variants[vidx];
        let outer = self.enter_operands();
        let mut ops: Vec<Option<Operand>> = vec![None; variant.fields.len()];
        let base = match tail {
            hir::StructTail::Base(base) => Some(*base),
            _ => None,
        };
        let values: Vec<_> = fields.iter().map(|f| f.expr).collect();
        let (mut b, values) = self.operands(block, &values, base);
        for (o, &i) in values.into_iter().zip(&indices) {
            if i < ops.len() {
                ops[i] = Some(o);
            }
        }
        if adt_def.is_union() {
            let (i, o) = ops
                .iter()
                .enumerate()
                .find_map(|(i, o)| o.clone().map(|o| (i, o)))
                .unwrap_or((0, Operand::unit()));
            self.assign(
                b,
                dest,
                Rvalue::Aggregate(AggregateKind::Adt(adt, 0, args, Some(i as u32)), vec![o]),
                span,
            );
            self.leave_scope(b, outer, span);
            return b;
        }
        if let Some(base) = base {
            let (nb, bp) = self.as_place(b, base, false);
            b = nb;
            for (i, o) in ops.iter_mut().enumerate() {
                if o.is_none() {
                    let fty = crate::normalize_erasing(self.tcx, variant.fields[i].ty.subst(args));
                    let fty = self.norm(fty);
                    *o = Some(self.operand_from_place(bp.field(i as u32, fty), fty));
                }
            }
        }
        let ops: Vec<Operand> = ops
            .into_iter()
            .zip(&variant.fields)
            .map(|(value, field)| match (value, field.default) {
                (Some(value), _) => value,
                (None, Some(default)) => {
                    let ty = crate::normalize_erasing(self.tcx, field.ty.subst(args));
                    Operand::constant(self.norm(ty), ConstValue::FieldDefault(default, args))
                }
                (None, None) => unreachable!("missing field in a checked initializer"),
            })
            .collect();
        self.assign(
            b,
            dest,
            Rvalue::Aggregate(AggregateKind::Adt(adt, vidx as u32, args, None), ops),
            span,
        );
        self.note_value(b, Written::Path(path));
        let last = self.blocks[b.index()].stmts.len();
        if let (Some(facts), Some(last), false) =
            (&mut self.facts, last.checked_sub(1), indices.is_sorted())
        {
            let rest = (0..variant.fields.len()).filter(|i| !indices.contains(i));
            let order = indices.iter().copied().chain(rest).collect();
            facts.orders.insert((b, last), order);
        }
        self.leave_scope(b, outer, span);
        b
    }

    pub(crate) fn block_into(
        &mut self,
        dest: Place,
        block: BasicBlock,
        blk: &'h hir::Block,
    ) -> BasicBlock {
        let outer = self.enter_variable_scope();
        let mut b = block;
        for s in &blk.stmts {
            b = self.stmt(b, s);
        }
        let end = match blk.tail {
            Some(t) if self.drops_temporaries_early(blk.span) => self.terminating_into(dest, b, t),
            Some(t) => self.expr_into(dest, b, t),
            None => {
                self.assign(b, dest, Rvalue::Use(Operand::unit()), blk.span);
                b
            }
        };
        self.leave_scope(end, outer, blk.span);
        end
    }

    fn stmt(&mut self, block: BasicBlock, s: &'h hir::Stmt) -> BasicBlock {
        match &s.kind {
            hir::StmtKind::Let {
                pat,
                ty,
                init,
                els,
                super_,
            } => {
                let written = ty.as_ref();
                let Some(init) = init else {
                    // `let x;`: declared now, assigned later.
                    self.declare_unassigned(block, *pat);
                    if let hir::PatKind::Binding { local, .. } = self.hir.pat(*pat).kind {
                        let place = self.var_place(local);
                        self.note_type(&place, written, true);
                    }
                    return block;
                };
                if *super_ {
                    // It behaves like a temporary of the expression the block is in, or
                    // like the variables of the `let` that expression initializes.
                    let extended = self.extended_super_lets.get(pat).copied();
                    let scope = extended.unwrap_or(self.temporaries);
                    let variables = std::mem::replace(&mut self.variables, scope);
                    if extended.is_some() {
                        self.extend_initializer(*init, Some(*pat), scope);
                    }
                    let end = self.let_into(block, *pat, written, *init);
                    self.variables = variables;
                    return end;
                }
                let scope = self.variables;
                let first = self.scopes[scope].len();
                self.extend_initializer(*init, Some(*pat), scope);
                let outer = self.enter_scope(false);
                let Some(els) = els else {
                    let end = self.let_into(block, *pat, written, *init);
                    self.note_declared(end, *pat);
                    self.leave_scope(end, outer, s.span);
                    return end;
                };
                // `let pat = init else { … };`: no temporary is left in the `else` block.
                let (b, place) = self.matched_place(block, *init, &[*pat]);
                self.note_type(&place, written, false);
                let extended = self.scopes[scope][first..].to_vec();
                let yes = self.new_block();
                let no = self.new_block();
                self.test_and_bind(b, *pat, place, yes, no);
                self.end_scopes(no, self.scopes.len() - 1, s.span);
                self.leave_scope(yes, outer, s.span);
                for local in extended.into_iter().rev() {
                    self.push(no, StatementKind::StorageDead(local), s.span);
                }
                let tmp = self.temp(Ty::UNIT, s.span);
                let outer = self.enter_scope(false);
                let end = self.block_into(Place::local(tmp), no, els);
                self.forget_scope(outer);
                self.terminate(end, TerminatorKind::Unreachable, s.span);
                yes
            }
            hir::StmtKind::Expr(x) => {
                let outer = self.enter_scope(false);
                let ty = self.expr_ty_adjusted(*x);
                let value = self.new_local(ty, None, s.span, true);
                let end = self.expr_into(Place::local(value), block, *x);
                let scope = self.temporaries;
                self.scopes[scope].push(value);
                self.leave_scope(end, outer, s.span);
                end
            }
        }
    }

    /// Evaluates an initializer and binds an irrefutable pattern to it.
    fn let_into(
        &mut self,
        block: BasicBlock,
        pat: hir::PatId,
        written: Option<&'h hir::Ty>,
        init: ExprId,
    ) -> BasicBlock {
        // A plain binding: evaluate straight into the variable.
        if let hir::PatKind::Binding {
            mode: hir::BindingMode::Value { .. },
            local,
            sub: None,
        } = self.hir.pat(pat).kind
            && !self.tr.pat_adjustments.contains_key(&pat)
        {
            let place = self.var_place(local);
            self.note_type(&place, written, true);
            let end = self.expr_into(place.clone(), block, init);
            // It's dropped before what it borrows from.
            let scope = &mut self.scopes[self.variables];
            scope.retain(|local| *local != place.local);
            scope.push(place.local);
            return end;
        }
        let (b, place) = self.matched_place(block, init, &[pat]);
        self.note_type(&place, written, false);
        self.bind_irrefutable(b, pat, place)
    }

    /// Branches on a condition: `if` conditions may contain `let` and `&&` chains.
    pub(crate) fn test_cond(
        &mut self,
        block: BasicBlock,
        cond: ExprId,
        yes: BasicBlock,
        no: BasicBlock,
    ) {
        let span = self.span_of(cond);
        match &self.hir.expr(cond).kind {
            ExprKind::Let { pat, init } => {
                let (b, place) = self.matched_place(block, *init, &[*pat]);
                self.test_and_bind(b, *pat, place, yes, no);
            }
            ExprKind::Binary(BinOpKind::And, l, r) => {
                let mid = self.new_block();
                self.test_cond(block, *l, mid, no);
                self.test_cond(mid, *r, yes, no);
            }
            ExprKind::Binary(BinOpKind::Or, l, r) => {
                let mid = self.new_block();
                self.test_cond(block, *l, yes, mid);
                self.test_cond(mid, *r, yes, no);
            }
            _ => {
                // A boolean condition and each lazy-boolean operand have
                // their own temporary scope. Keep the result outside that
                // scope, then release borrows/guards before taking a branch.
                // `let` scrutinees above retain their pattern-binding lifetime.
                let result = self.temp(Ty::BOOL, span);
                let b = self.terminating_into(Place::local(result), block, cond);
                self.terminate(
                    b,
                    TerminatorKind::SwitchInt {
                        discr: Operand::Copy(Place::local(result)),
                        targets: vec![(0, no)],
                        otherwise: yes,
                    },
                    span,
                );
            }
        }
    }
}

/// How an `as` cast converts.
pub(crate) fn cast_kind(b: &Builder<'_, '_>, from: Ty, to: Ty) -> Option<CastKind> {
    if from == to {
        return None;
    }
    let is_int = |t: Ty| {
        matches!(
            t.kind(),
            TyKind::Int(_) | TyKind::Uint(_) | TyKind::Bool | TyKind::Char
        )
    };
    let is_float = |t: Ty| matches!(t.kind(), TyKind::Float(_));
    let is_ptr = |t: Ty| {
        matches!(
            t.kind(),
            TyKind::RawPtr(..) | TyKind::Ref(..) | TyKind::FnPtr(_)
        )
    };
    Some(match (*from.kind(), *to.kind()) {
        _ if is_int(from) && is_int(to) => CastKind::IntToInt,
        _ if is_int(from) && is_float(to) => CastKind::IntToFloat,
        _ if is_float(from) && is_int(to) => CastKind::FloatToInt,
        _ if is_float(from) && is_float(to) => CastKind::FloatToFloat,
        (TyKind::FnDef(..), TyKind::FnPtr(_)) => CastKind::ReifyFnPointer,
        (TyKind::FnDef(..), _) => CastKind::ReifyFnPointer,
        (TyKind::Closure(..), TyKind::FnPtr(_)) => CastKind::ClosureFnPointer,
        _ if is_ptr(from) && is_ptr(to) => CastKind::PtrToPtr,
        _ if is_ptr(from) && is_int(to) => CastKind::PtrToAddr,
        _ if is_int(from) && is_ptr(to) => CastKind::AddrToPtr,
        (TyKind::Adt(..), _) if is_int(to) => {
            let _ = b;
            CastKind::IntToInt
        }
        _ => CastKind::Transmute,
    })
}

pub(crate) fn mask_of(t: Ty, pw: u32) -> u128 {
    let bits = urc_ty::consteval::int_bits(t, pw);
    if bits >= 128 {
        u128::MAX
    } else {
        (1u128 << bits) - 1
    }
}

pub(crate) fn int_min(t: Ty, pw: u32) -> u128 {
    let bits = urc_ty::consteval::int_bits(t, pw);
    (1u128 << (bits - 1)) & mask_of(t, pw)
}

fn unescape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut chars = s.chars().peekable();
    while let Some(c) = chars.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        match chars.next() {
            Some('n') => out.push('\n'),
            Some('r') => out.push('\r'),
            Some('t') => out.push('\t'),
            Some('\\') => out.push('\\'),
            Some('0') => out.push('\0'),
            Some('\'') => out.push('\''),
            Some('"') => out.push('"'),
            Some('x') => {
                let hex: String = [chars.next().unwrap_or('0'), chars.next().unwrap_or('0')]
                    .iter()
                    .collect();
                out.push(u8::from_str_radix(&hex, 16).unwrap_or(0) as char);
            }
            Some('u') => {
                chars.next();
                let mut hex = String::new();
                for c in chars.by_ref() {
                    if c == '}' {
                        break;
                    }
                    if c != '_' {
                        hex.push(c);
                    }
                }
                out.push(
                    char::from_u32(u32::from_str_radix(&hex, 16).unwrap_or(0))
                        .unwrap_or('\u{fffd}'),
                );
            }
            Some('\n') => {
                while chars.peek().is_some_and(|&c| is_skipped_space(c)) {
                    chars.next();
                }
            }
            Some(other) => out.push(other),
            None => {}
        }
    }
    out
}

fn unescape_bytes(s: &str) -> Vec<u8> {
    let mut out = Vec::with_capacity(s.len());
    let b = s.as_bytes();
    let mut i = 0;
    while i < b.len() {
        if b[i] != b'\\' {
            out.push(b[i]);
            i += 1;
            continue;
        }
        i += 1;
        match b.get(i) {
            Some(b'n') => out.push(b'\n'),
            Some(b'r') => out.push(b'\r'),
            Some(b't') => out.push(b'\t'),
            Some(b'\\') => out.push(b'\\'),
            Some(b'0') => out.push(0),
            Some(b'\'') => out.push(b'\''),
            Some(b'"') => out.push(b'"'),
            Some(b'x') => {
                let hex = std::str::from_utf8(&b[i + 1..(i + 3).min(b.len())]).unwrap_or("0");
                out.push(u8::from_str_radix(hex, 16).unwrap_or(0));
                i += 2;
            }
            // In a C string.
            Some(b'u') => {
                let end = b[i..]
                    .iter()
                    .position(|&c| c == b'}')
                    .map_or(b.len(), |n| i + n);
                let hex: String = (b[i..end].iter().skip(2).map(|&c| c as char))
                    .filter(|&c| c != '_')
                    .collect();
                let c = u32::from_str_radix(&hex, 16).ok().and_then(char::from_u32);
                let c = c.unwrap_or(char::REPLACEMENT_CHARACTER);
                out.extend_from_slice(c.encode_utf8(&mut [0; 4]).as_bytes());
                i = end;
            }
            Some(b'\n') => {
                while i + 1 < b.len() && is_skipped_space(b[i + 1] as char) {
                    i += 1;
                }
            }
            Some(&c) => out.push(c),
            None => {}
        }
        i += 1;
    }
    out
}
