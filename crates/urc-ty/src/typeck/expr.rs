//! Expressions.

use super::{Adjust, Adjustment, Expectation, FnCtxt, LoopCtxt};
use crate::lower_ty::TyLowerer;
use crate::ty::*;
use urc_hir as hir;
use urc_hir::{BorrowKind, DefId, ExprId, ExprKind, Mutability, PatId, PatKind};
use urc_span::{Diag, Span};
use urc_syntax::token::LitKind;

impl<'a, 'h> FnCtxt<'a, 'h> {
    fn with_union_place<R>(&self, place: ExprId, check: impl FnOnce() -> R) -> R {
        let previous = self.union_place.replace(Some(place));
        let result = check();
        self.union_place.set(previous);
        result
    }

    pub(crate) fn write_ty(&self, e: ExprId, t: Ty) {
        self.r.borrow_mut().expr_tys[e.index()] = t;
    }

    pub(crate) fn add_adjustments(&self, e: ExprId, adj: Vec<Adjustment>) {
        if adj.is_empty() {
            return;
        }
        self.r
            .borrow_mut()
            .adjustments
            .entry(e)
            .or_default()
            .extend(adj);
    }

    pub(crate) fn span(&self, e: ExprId) -> Span {
        self.body.expr(e).span
    }

    /// Lowers a type written in the body (`_` and missing arguments infer).
    pub(crate) fn lower_ty(&self, t: &hir::Ty) -> Ty {
        let infer = |span: Span| self.next_ty_var(span);
        let infer_const = |ty: Ty| self.infcx.new_const_var(ty);
        let lowered = TyLowerer::with_infer(self.tcx, self.owner, &infer, &infer_const).lower(t);
        // In `<_ as Trait<u8>>::Out` what `Trait` asks of its parameters can tell the `_`.
        if lowered.has_aliases() && lowered.has_infer() {
            let mut projections = super::method::Projections(Vec::new());
            crate::fold::TypeFolder::fold_ty(&mut projections, lowered);
            for alias in projections.0 {
                if alias.args.has_infer()
                    && let Some(trait_) = self.tcx.assoc_container(alias.def)
                    && self.tcx.is_trait(trait_)
                {
                    let count = self.tcx.generics_of(trait_).count() as usize;
                    let args = alias.args.truncate(count);
                    self.register_trait(trait_, args, t.span);
                    for p in self.tcx.predicates_of(trait_).iter() {
                        self.register(p.subst(args), t.span);
                    }
                }
            }
        }
        self.normalize(lowered)
    }

    /// The type in front of `::item` in an expression (`Vec::new`, `ControlFlow::from_try`):
    /// parameters without arguments are inferred, not defaulted.
    pub(crate) fn lower_value_path_ty(&self, t: &hir::Ty) -> Ty {
        let infer = |span: Span| self.next_ty_var(span);
        let infer_const = |ty: Ty| self.infcx.new_const_var(ty);
        let mut lowerer = TyLowerer::with_infer(self.tcx, self.owner, &infer, &infer_const);
        lowerer.value_path = true;
        let t = lowerer.lower(t);
        self.normalize(t)
    }

    pub(crate) fn check_expr(&self, e: ExprId) -> Ty {
        self.check_expr_with(e, Expectation::None)
    }

    pub(crate) fn check_expr_with(&self, e: ExprId, expected: Expectation) -> Ty {
        let old = self.diverges.replace(false);
        let ty = self.check_expr_kind(e, expected);
        self.write_ty(e, ty);
        if self.shallow(ty).is_never() {
            self.diverges.set(true);
        }
        self.diverges.set(self.diverges.get() | old);
        ty
    }

    /// Checks `e` and requires exactly `ty` (no coercion).
    pub(crate) fn check_expr_has_type(&self, e: ExprId, ty: Ty) -> Ty {
        let t = self.check_expr_with(e, Expectation::HasType(ty));
        if self.shallow(t).is_never() {
            self.add_adjustments(
                e,
                vec![Adjustment {
                    kind: Adjust::NeverToAny,
                    target: ty,
                }],
            );
            return ty;
        }
        self.demand_eq(self.span(e), ty, t);
        ty
    }

    /// `e`'s type `t`, except that a `!` becomes whatever its use asks for.
    pub(crate) fn never_to_any(&self, e: ExprId, t: Ty) -> Ty {
        if !self.shallow(t).is_never() {
            return t;
        }
        let target = self.next_ty_var(self.span(e));
        self.demand_coerce(e, t, target);
        target
    }

    /// Checks what `pats` match on. A `!` matches patterns of any type, unless they bind a
    /// reference to it or it is a place none of them reads.
    fn check_scrutinee(&self, e: ExprId, mut pats: impl Iterator<Item = PatId> + Clone) -> Ty {
        let t = self.check_expr(e);
        if self.shallow(t).is_never()
            && pats.clone().next().is_some()
            && !pats.clone().any(|p| self.binds_by_ref(p))
            && (!self.is_place(e) || pats.all(|p| self.pat_reads(p)))
        {
            return self.never_to_any(e, t);
        }
        t
    }

    /// Whether a pattern has a `ref` binding.
    fn binds_by_ref(&self, p: PatId) -> bool {
        matches!(
            self.body.pat(p).kind,
            PatKind::Binding {
                mode: hir::BindingMode::Ref { .. },
                ..
            }
        ) || (self.body.pat_children(p).into_iter()).any(|p| self.binds_by_ref(p))
    }

    /// Whether matching a place against a pattern surely reads it.
    fn pat_reads(&self, p: PatId) -> bool {
        match &self.body.pat(p).kind {
            PatKind::Wild => false,
            PatKind::Or(pats) => pats.iter().all(|&p| self.pat_reads(p)),
            _ => true,
        }
    }

    /// Whether `e` names a place rather than making a value.
    fn is_place(&self, e: ExprId) -> bool {
        match &self.body.expr(e).kind {
            ExprKind::Path(hir::QPath::Resolved(_, path)) => matches!(
                path.res,
                hir::Res::Local(..) | hir::Res::Def(hir::DefKind::Static { .. }, _)
            ),
            ExprKind::Type(x, _) => self.is_place(*x),
            ExprKind::Unary(hir::UnOp::Deref, _) | ExprKind::Field(..) | ExprKind::Index(..) => {
                true
            }
            _ => false,
        }
    }

    /// Checks `e` and coerces it to `ty`.
    pub(crate) fn check_expr_coercible_to(&self, e: ExprId, ty: Ty) -> Ty {
        let t = self.check_expr_with(e, Expectation::HasType(ty));
        self.demand_coerce(e, t, ty);
        ty
    }

    fn check_expr_kind(&self, e: ExprId, expected: Expectation) -> Ty {
        let expr = self.body.expr(e);
        let span = expr.span;
        match &expr.kind {
            ExprKind::Lit(l) => self.check_lit(l, expected),
            ExprKind::Path(q) => self.check_path_expr(e, q, expected),
            ExprKind::Call(f, args) => self.check_call(e, *f, args, expected),
            ExprKind::MethodCall {
                receiver,
                segment,
                args,
            } => self.check_method_call(e, *receiver, segment, args, expected),
            ExprKind::Binary(op, l, r) => self.check_binop(e, *op, *l, *r, expected),
            ExprKind::Unary(op, x) => self.check_unop(e, *op, *x, expected),
            ExprKind::Cast(x, t) => {
                let target = self.lower_ty(t);
                if let Some(h) = expected.only_has_type() {
                    let _ = self.infcx.unify(target, h);
                }
                // A hint for literals, not a constraint on a typed operand.
                let from = self.check_expr_with(*x, Expectation::Castable(target));
                self.check_cast(e, *x, from, target);
                target
            }
            ExprKind::Type(x, t) => {
                let target = self.lower_ty(t);
                self.check_expr_has_type(*x, target)
            }
            ExprKind::AddrOf(kind, m, x) => {
                let hint = expected
                    .only_has_type()
                    .and_then(|t| match *self.shallow(t).kind() {
                        TyKind::Ref(inner, _) | TyKind::RawPtr(inner, _) => Some(inner),
                        _ => None,
                    });
                // An unsized hint (`&[T]`, `&dyn Tr` expected) only helps an array literal:
                // `&[&a, &b]` as `&[&dyn Debug]` coerces each element (rustc's rvalue hint).
                let is_array_lit = matches!(
                    self.body.expr(*x).kind,
                    ExprKind::Array(_) | ExprKind::Repeat(..)
                );
                let is_closure = self.is_closure_or_ref(*x);
                let hint = hint.filter(|h| match *self.shallow(*h).kind() {
                    TyKind::Slice(_) => is_array_lit,
                    TyKind::Str => false,
                    TyKind::Dynamic(_) => is_closure,
                    TyKind::Adt(d, args) => {
                        let adt = self.tcx.adt_def(d);
                        if adt.is_struct()
                            && let Some(last) = adt.variants.first().and_then(|v| v.fields.last())
                        {
                            let t = last.ty.subst(args);
                            !matches!(
                                self.shallow(t).kind(),
                                TyKind::Str
                                    | TyKind::Slice(_)
                                    | TyKind::Dynamic(_)
                                    | TyKind::Adt(..)
                                    | TyKind::Tuple(_)
                            )
                        } else {
                            true
                        }
                    }
                    _ => true,
                });
                let check = || match hint {
                    Some(h) => self.check_expr_with(*x, Expectation::HasType(h)),
                    None => self.check_expr(*x),
                };
                let t = if *kind == BorrowKind::Raw {
                    let previous = self.raw_borrow_place.replace(Some(*x));
                    let ty = self.with_union_place(*x, check);
                    self.raw_borrow_place.set(previous);
                    ty
                } else {
                    check()
                };
                match kind {
                    BorrowKind::Raw => Ty::ptr(t, *m),
                    _ => Ty::reference(t, *m),
                }
            }
            ExprKind::Field(base, name) => self.check_field(e, *base, *name),
            ExprKind::Index(base, idx, _) => self.check_index(e, *base, *idx),
            ExprKind::Tuple(es) => {
                let hints: Vec<Option<Ty>> = match expected.only_has_type().map(|t| self.shallow(t))
                {
                    Some(t) if t.tuple_fields().len() == es.len() => {
                        t.tuple_fields().iter().map(|&t| Some(t)).collect()
                    }
                    _ => vec![None; es.len()],
                };
                let tys: Vec<Ty> = es
                    .iter()
                    .zip(hints)
                    .map(|(&x, h)| match h {
                        Some(h) => self.check_expr_coercible_to(x, h),
                        None => {
                            let t = self.check_expr(x);
                            self.never_to_any(x, t)
                        }
                    })
                    .collect();
                Ty::tuple(&tys)
            }
            ExprKind::Array(es) => {
                let hint = match expected
                    .only_has_type()
                    .map(|t| self.shallow(t))
                    .map(|t| *t.kind())
                {
                    // An unknown type would be that of the first element, not of them all.
                    Some(TyKind::Array(t, _)) | Some(TyKind::Slice(t))
                        if !self.structurally_resolve(t).is_ty_var() =>
                    {
                        Some(t)
                    }
                    _ => None,
                };
                let elem = if let Some(elem) = hint {
                    for &x in es {
                        self.check_expr_coercible_to(x, elem);
                    }
                    elem
                } else if es.is_empty() {
                    self.next_ty_var(span)
                } else {
                    // All elements participate in inference. In particular a
                    // later `&[T]` can unsize an earlier `&[T; N]`.
                    let first = self.check_expr(es[0]);
                    let mut elements = vec![(es[0], first)];
                    for &x in &es[1..] {
                        // Preserve contextual typing from earlier elements for
                        // closures and numeric literals, without fixing the
                        // final common type to the first element.
                        let hint = if matches!(
                            &self.body.expr(x).kind,
                            ExprKind::Match {
                                source: hir::MatchSource::Try,
                                ..
                            }
                        ) && matches!(*self.shallow(first).kind(), TyKind::Ref(inner, _)
                            if matches!(inner.kind(), TyKind::Array(..)))
                        {
                            // The success arm can produce a slice that widens
                            // the provisional array-reference element type.
                            Expectation::None
                        } else {
                            Expectation::HasType(first)
                        };
                        let ty = self.check_expr_with(x, hint);
                        elements.push((x, ty));
                    }
                    self.coerce_branches(&elements, Expectation::None, span)
                };
                Ty::array(elem, Const::from_usize(es.len() as u64))
            }
            ExprKind::Repeat(x, count) => {
                let elem = match expected
                    .only_has_type()
                    .map(|t| self.shallow(t))
                    .map(|t| *t.kind())
                {
                    Some(TyKind::Array(t, _)) => t,
                    _ => self.next_ty_var(span),
                };
                self.check_expr_coercible_to(*x, elem);
                let infer = |s: Span| self.next_ty_var(s);
                let infer_const = |ty: Ty| self.infcx.new_const_var(ty);
                let len = TyLowerer::with_infer(self.tcx, self.owner, &infer, &infer_const)
                    .lower_const_arg(count, Ty::USIZE);
                self.repeats.borrow_mut().push((*x, elem, len));
                Ty::array(elem, len)
            }
            ExprKind::Struct { path, fields, tail } => {
                self.check_struct(e, path, fields, tail, expected)
            }
            ExprKind::If { cond, then, els } => self.check_if(*cond, *then, *els, expected, span),
            ExprKind::Let { pat, init } => {
                let t = self.check_scrutinee(*init, std::iter::once(*pat));
                self.check_pat_top(*pat, t, false);
                Ty::BOOL
            }
            ExprKind::Loop { body, id, source } => {
                let can_break_value = matches!(source, hir::LoopSource::Loop);
                let break_ty = if can_break_value {
                    expected.only_has_type()
                } else {
                    Some(Ty::UNIT)
                };
                self.loops.borrow_mut()[id.index()] = Some(LoopCtxt {
                    break_ty,
                    may_break: false,
                });
                self.check_block(body, Expectation::HasType(Ty::UNIT));
                let ctx = self.loops.borrow_mut()[id.index()].take().unwrap();
                if !ctx.may_break {
                    self.diverges.set(true);
                    return Ty::NEVER;
                }
                self.diverges.set(false);
                ctx.break_ty.unwrap_or(Ty::NEVER)
            }
            ExprKind::Match {
                scrutinee, arms, ..
            } => self.check_match(*scrutinee, arms, expected, span),
            ExprKind::Block(b, label) => {
                if let Some(id) = label {
                    self.loops.borrow_mut()[id.index()] = Some(LoopCtxt {
                        break_ty: expected.only_has_type(),
                        may_break: false,
                    });
                }
                let t = self.check_block(b, expected);
                if let Some(id) = label {
                    let ctx = self.loops.borrow_mut()[id.index()].take().unwrap();
                    if ctx.may_break {
                        let bt = ctx.break_ty.unwrap_or(t);
                        if let Some(tail) = b.tail {
                            self.demand_coerce(tail, t, bt);
                        } else if !self.shallow(t).is_never() {
                            self.demand_eq(span, bt, t);
                        }
                        self.diverges.set(false);
                        return bt;
                    }
                }
                t
            }
            ExprKind::Assign(l, r) => {
                let lt = self.with_union_place(*l, || self.check_expr(*l));
                self.check_expr_coercible_to(*r, lt);
                Ty::UNIT
            }
            ExprKind::AssignOp(op, l, r) => self.check_assign_op(e, *op, *l, *r),
            ExprKind::Break { target, value } => {
                let Some(target) = target else {
                    if let Some(v) = value {
                        self.check_expr(*v);
                    }
                    return Ty::NEVER;
                };
                let break_ty = self.loops.borrow()[target.index()]
                    .as_ref()
                    .map(|c| c.break_ty);
                let Some(break_ty) = break_ty else {
                    // A break out of a closure (rejected by rustc too).
                    return Ty::NEVER;
                };
                let ty = match (value, break_ty) {
                    (Some(v), Some(bt)) => self.check_expr_coercible_to(*v, bt),
                    (Some(v), None) => {
                        let ty = self.check_expr(*v);
                        // A `break` in the value itself may have said what the type is.
                        let inner = self.loops.borrow()[target.index()]
                            .as_ref()
                            .and_then(|c| c.break_ty);
                        if let Some(bt) = inner {
                            self.demand_coerce(*v, ty, bt);
                        }
                        ty
                    }
                    (None, Some(bt)) => {
                        self.demand_eq(span, bt, Ty::UNIT);
                        Ty::UNIT
                    }
                    (None, None) => Ty::UNIT,
                };
                if let Some(ctx) = self.loops.borrow_mut()[target.index()].as_mut() {
                    ctx.may_break = true;
                    // `break loop {}` leaves the type to the others.
                    if ctx.break_ty.is_none() && !self.shallow(ty).is_never() {
                        ctx.break_ty = Some(ty);
                    }
                }
                Ty::NEVER
            }
            ExprKind::Continue { .. } => Ty::NEVER,
            ExprKind::Return(v) => {
                let ret = *self.ret_tys.borrow().last().unwrap_or(&Ty::UNIT);
                match v {
                    Some(v) => {
                        self.check_expr_coercible_to(*v, ret);
                    }
                    None => {
                        if !self.demand_eq_silent(ret, Ty::UNIT) {
                            self.emit(Diag::error("mismatched types").code("E0069").span(
                                span,
                                format!("expected `{}`, found `()`", self.resolve(ret)),
                            ));
                        }
                    }
                }
                Ty::NEVER
            }
            ExprKind::Become(x) => {
                self.check_expr(*x);
                Ty::NEVER
            }
            ExprKind::Closure(id) => self.check_closure(e, *id, expected),
            ExprKind::ConstBlock(x) => self.check_expr_with(*x, expected),
            ExprKind::Yield(v) => {
                match (self.yield_ty.get(), v) {
                    (Some(ty), Some(v)) => {
                        self.check_expr_coercible_to(*v, ty);
                    }
                    (Some(ty), None) => {
                        self.demand_eq(span, ty, Ty::UNIT);
                    }
                    (None, _) => {
                        self.emit(
                            Diag::error("yield expression outside of coroutine literal")
                                .code("E0627")
                                .span(span, ""),
                        );
                    }
                }
                Ty::UNIT
            }
            ExprKind::Await(x) => self.check_await(*x, span),
            ExprKind::FormatArgs(f) => {
                let types: Vec<_> = f.args.iter().map(|&a| self.check_expr(a)).collect();
                if let Some(argument) = self.tcx.lang_item("format_argument") {
                    for piece in &f.template {
                        let hir::FormatPiece::Placeholder { arg, trait_, spec } = piece else {
                            continue;
                        };
                        if let Some(&ty) = types.get(*arg) {
                            let name = urc_span::Symbol::intern(trait_.argument_constructor());
                            let ctor = self
                                .tcx
                                .inherent_impls(crate::collect::SimplifiedType::Adt(argument), name)
                                .find_map(|imp| self.tcx.assoc_item(imp, name, true));
                            if let Some(ctor) = ctor {
                                let args = Args::from_tys(&[ty]);
                                for predicate in self.tcx.predicates_of(ctor).iter() {
                                    self.register(predicate.subst(args), span);
                                }
                            }
                        }
                        for count in [&spec.width, &spec.precision] {
                            if let Some(hir::FormatCount::Arg(index)) = count
                                && let Some(&ty) = types.get(*index)
                            {
                                // It's used through a reference, which coerces.
                                self.demand_eq(span, Ty::USIZE, self.behind_references(ty));
                            }
                        }
                    }
                }
                match self.tcx.lang_item("format_arguments") {
                    Some(d) => Ty::adt(d, Args::EMPTY),
                    None => {
                        self.err(
                            span,
                            "`format_args!` needs the `format_arguments` lang item (core)",
                        );
                        Ty::ERROR
                    }
                }
            }
            ExprKind::InlineAsm(asm) => self.check_asm(asm, span),
            ExprKind::OffsetOf(t, fields) => {
                let container = self.lower_ty(t);
                self.check_offset_of(e, container, fields);
                Ty::USIZE
            }
            ExprKind::Err => Ty::ERROR,
        }
    }

    fn behind_references(&self, mut ty: Ty) -> Ty {
        loop {
            ty = self.shallow(ty);
            match *ty.kind() {
                TyKind::Ref(inner, _) => ty = inner,
                _ => return ty,
            }
        }
    }

    pub(crate) fn demand_eq_silent(&self, a: Ty, b: Ty) -> bool {
        self.infcx.unify(a, b).is_ok()
    }

    fn check_lit(&self, l: &hir::Lit, expected: Expectation) -> Ty {
        match l.kind {
            LitKind::Integer => {
                if !l.suffix.as_str().is_empty() {
                    return match urc_hir::PrimTy::from_name(l.suffix) {
                        Some(p) => crate::lower_ty::prim_ty(p),
                        None => {
                            self.err(
                                l.span,
                                format!("invalid suffix `{}` for number literal", l.suffix),
                            );
                            Ty::ERROR
                        }
                    };
                }
                if let Some(h) = expected.hint() {
                    let h = self.shallow(h);
                    if h.is_integral() || matches!(h.kind(), TyKind::Infer(InferTy::IntVar(_))) {
                        return h;
                    }
                    // `65 as char`, `!0 as *const T`.
                    match h.kind() {
                        TyKind::Char => return Ty::U8,
                        TyKind::RawPtr(..) | TyKind::FnDef(..) | TyKind::FnPtr(..) => {
                            return Ty::USIZE;
                        }
                        _ => {}
                    }
                }
                self.infcx.new_int_var()
            }
            LitKind::Float => {
                match l.suffix.as_str() {
                    "f32" => return Ty::F32,
                    "f64" => return Ty::F64,
                    "f16" => return Ty::F16,
                    "f128" => return Ty::F128,
                    "" => {}
                    s => {
                        self.err(l.span, format!("invalid suffix `{s}` for float literal"));
                        return Ty::ERROR;
                    }
                }
                if let Some(h) = expected.hint() {
                    let h = self.shallow(h);
                    if h.is_float() {
                        return h;
                    }
                }
                self.infcx.new_float_var()
            }
            LitKind::Str | LitKind::StrRaw(_) => Ty::reference(Ty::STR, Mutability::Not),
            LitKind::ByteStr | LitKind::ByteStrRaw(_) => {
                let len = byte_str_len(l.symbol.as_str(), matches!(l.kind, LitKind::ByteStrRaw(_)));
                Ty::reference(
                    Ty::array(Ty::U8, Const::from_usize(len as u64)),
                    Mutability::Not,
                )
            }
            LitKind::CStr | LitKind::CStrRaw(_) => match self.tcx.lang_item("CStr") {
                Some(d) => Ty::reference(Ty::adt(d, Args::EMPTY), Mutability::Not),
                None => {
                    self.err(l.span, "C string literals need the `CStr` lang item (core)");
                    Ty::ERROR
                }
            },
            LitKind::Char => Ty::CHAR,
            LitKind::Byte => Ty::U8,
            LitKind::Bool => Ty::BOOL,
            LitKind::Err => Ty::ERROR,
        }
    }

    // ---------------------------------------------------------------------------------------
    // Blocks and control flow

    pub(crate) fn check_block(&self, b: &hir::Block, expected: Expectation) -> Ty {
        let check = || {
            for s in &b.stmts {
                self.check_stmt(s);
            }
            match b.tail {
                Some(t) => {
                    let ty = self.check_expr_with(t, expected);
                    // `&{ panic!() }` where a `&u8` is expected: the block is a `u8`.
                    if self.shallow(ty).is_never()
                        && let Some(want) = expected.only_has_type()
                        && let want = self.shallow(want)
                        && !matches!(
                            want.kind(),
                            TyKind::Never
                                | TyKind::Infer(_)
                                | TyKind::Str
                                | TyKind::Slice(_)
                                | TyKind::Dynamic(_)
                        )
                    {
                        self.demand_coerce(t, ty, want);
                        return want;
                    }
                    // It's what is last in a block that is converted, before the temporaries
                    // of that are gone. `{ self.buffer }` where a reference is expected
                    // borrows the field again and doesn't move out of it.
                    if let TyKind::Ref(..) = self.shallow(ty).kind()
                        && let Some(want) = expected.only_has_type()
                        && let want = self.shallow(want)
                        && matches!(want.kind(), TyKind::Ref(..) | TyKind::RawPtr(..))
                        && (self.infcx.commit_if_ok(|| self.try_coerce(t, ty, want))).is_ok()
                    {
                        return want;
                    }
                    ty
                }
                None => {
                    if self.diverges.get() {
                        Ty::NEVER
                    } else {
                        Ty::UNIT
                    }
                }
            }
        };
        let old = self.diverges.replace(false);
        if let Some(s) = b.scope {
            self.block_scopes.borrow_mut().push(s);
        }
        let t = if b.unsafe_ {
            self.enter_unsafe(check)
        } else {
            check()
        };
        if b.scope.is_some() {
            self.block_scopes.borrow_mut().pop();
        }
        self.diverges.set(self.diverges.get() | old);
        t
    }

    fn check_stmt(&self, s: &hir::Stmt) {
        match &s.kind {
            hir::StmtKind::Let {
                pat, ty, init, els, ..
            } => {
                let decl = match ty {
                    Some(t) => self.lower_ty(t),
                    None => self.next_ty_var(s.span),
                };
                if let Some(init) = init {
                    if ty.is_some() {
                        self.check_expr_coercible_to(*init, decl);
                    } else {
                        let t = self.check_expr_with(*init, Expectation::None);
                        if self.shallow(t).is_never() {
                            self.demand_coerce(*init, t, decl);
                        } else {
                            self.demand_eq(self.span(*init), decl, t);
                        }
                    }
                }
                self.check_pat_top(*pat, decl, init.is_none() || els.is_some());
                if let Some(els) = els {
                    let saved = self.diverges.get();
                    let t = self.check_block(els, Expectation::HasType(Ty::NEVER));
                    let t = self.shallow(t);
                    if t.is_ty_var() {
                        self.demand_eq(els.span, Ty::NEVER, t);
                    } else if !t.is_never() {
                        self.emit(
                            Diag::error("`else` clause of `let...else` does not diverge")
                                .code("E0308")
                                .span(els.span, ""),
                        );
                    }
                    self.diverges.set(saved);
                }
            }
            hir::StmtKind::Expr(e) => {
                self.check_expr_with(*e, Expectation::None);
            }
        }
    }

    /// What branches are expected to be: a cast is no hint for their common type, and
    /// neither is a type that isn't known yet (they are merged on their own first).
    fn expected_of_branches(&self, expected: Expectation) -> Expectation {
        match expected {
            Expectation::HasType(t) if !self.structurally_resolve(t).is_ty_var() => expected,
            _ => Expectation::None,
        }
    }

    fn check_if(
        &self,
        cond: ExprId,
        then: ExprId,
        els: Option<ExprId>,
        expected: Expectation,
        span: Span,
    ) -> Ty {
        let expected = self.expected_of_branches(expected);
        self.check_expr_has_type(cond, Ty::BOOL);
        let cond_diverges = self.diverges.replace(false);
        let Some(els) = els else {
            let t = self.check_expr_with(then, Expectation::HasType(Ty::UNIT));
            self.demand_coerce(then, t, Ty::UNIT);
            self.diverges.set(cond_diverges);
            return Ty::UNIT;
        };
        // What the first branch settles is known in the second, as with the arms of a `match`.
        let mut merged = None;
        let mut branch = |branch: ExprId| {
            let ty = self.check_expr_with(branch, expected);
            if let Some(expected) = expected.only_has_type() {
                self.demand_coerce(branch, ty, expected);
            } else {
                self.merge_branch(&mut merged, ty);
            }
            let adjusted = self.r.borrow().expr_ty_adjusted(branch);
            (branch, adjusted)
        };
        let first = branch(then);
        let then_diverges = self.diverges.replace(false);
        let second = branch(els);
        let else_diverges = self.diverges.get();
        self.diverges
            .set(cond_diverges || (then_diverges && else_diverges));
        self.coerce_branches(&[first, second], expected, span)
    }

    fn check_match(
        &self,
        scrutinee: ExprId,
        arms: &[hir::Arm],
        expected: Expectation,
        span: Span,
    ) -> Ty {
        let expected = self.expected_of_branches(expected);
        let st = self.check_scrutinee(scrutinee, arms.iter().map(|arm| arm.pat));
        let scrut_diverges = self.diverges.replace(false);
        let mut branch_tys = Vec::new();
        let mut all_diverge = !arms.is_empty();
        // All patterns first: their bindings get their types from every one of them.
        for arm in arms {
            self.check_pat_top(arm.pat, st, true);
        }
        let mut merged = None;
        for arm in arms {
            if let Some(g) = arm.guard {
                self.check_expr_has_type(g, Ty::BOOL);
            }
            self.diverges.set(false);
            let t = self.check_expr_with(arm.body, expected);
            if let Some(exp_ty) = expected.only_has_type() {
                // Commit constraints before checking the following arm, but
                // pass the adjusted type to the final branch join so a deref
                // coercion is not appended a second time.
                self.demand_coerce(arm.body, t, exp_ty);
            } else {
                self.merge_branch(&mut merged, t);
            }
            all_diverge &= self.diverges.get();
            branch_tys.push((arm.body, self.r.borrow().expr_ty_adjusted(arm.body)));
        }
        self.diverges.set(scrut_diverges || all_diverge);
        if arms.is_empty() {
            self.diverges.set(true);
            return Ty::NEVER;
        }
        self.coerce_branches(&branch_tys, expected, span)
    }

    // ---------------------------------------------------------------------------------------
    // Calls

    pub(crate) fn check_call(
        &self,
        e: ExprId,
        f: ExprId,
        args: &[ExprId],
        expected: Expectation,
    ) -> Ty {
        let callee = self.check_expr(f);
        let callee = self.structurally_resolve(callee);
        let span = self.span(e);
        let mut legacy_indices = None;
        let sig = match *callee.kind() {
            TyKind::FnDef(d, fargs) => {
                let sig = self.tcx.fn_sig(d).subst(fargs);
                if sig.unsafe_ {
                    self.require_unsafe_call(d, span);
                }
                if let Some(item) = self.tcx.hir.get_item(d) {
                    legacy_indices = item.attrs.legacy_const_generics.clone();
                }
                Some(self.normalize_sig(sig))
            }
            TyKind::FnPtr(sig) => {
                if sig.unsafe_ {
                    self.require_unsafe(span, "call to unsafe function");
                }
                Some(sig)
            }
            TyKind::Closure(c, cargs) => self.closure_sig_now(c, cargs),
            TyKind::Error => None,
            _ => {
                // Overloaded: something implementing `Fn*` (possibly behind references).
                match self.check_overloaded_call(e, f, callee, args) {
                    Some(t) => return t,
                    None => {
                        self.emit(
                            Diag::error(format!(
                                "expected function, found `{}`",
                                self.resolve(callee)
                            ))
                            .code("E0618")
                            .span(self.span(f), "call expression requires function"),
                        );
                        for &a in args {
                            self.check_expr(a);
                        }
                        return Ty::ERROR;
                    }
                }
            }
        };
        let by_move = match *callee.kind() {
            TyKind::Closure(c, cargs) => self.call_by_move(c, cargs),
            _ => None,
        };
        let Some(sig) = sig else {
            for &a in args {
                self.check_expr(a);
            }
            return Ty::ERROR;
        };
        if let Some(indices) = legacy_indices
            && args.len() == sig.inputs().len() + indices.len()
        {
            let mut runtime_args = Vec::with_capacity(sig.inputs().len());
            for (idx, &arg) in args.iter().enumerate() {
                if let Some(param_index) = indices.iter().position(|&i| i == idx) {
                    if let TyKind::FnDef(_, fargs) = *callee.kind() {
                        if let Some(param) = fargs
                            .as_slice()
                            .iter()
                            .filter_map(|g| g.as_const())
                            .nth(param_index)
                        {
                            let ty = param.ty();
                            let actual = self.check_expr_with(arg, Expectation::HasType(ty));
                            self.demand_eq(self.span(arg), ty, actual);
                            let value = self.tcx.eval_const_argument(self.body, arg, ty);
                            if value
                                .is_none_or(|value| self.infcx.unify_const(param, value).is_err())
                            {
                                self.emit(
                                    Diag::error("expected a constant argument")
                                        .code("E0435")
                                        .span(self.span(arg), ""),
                                );
                            }
                        }
                    }
                } else {
                    runtime_args.push(arg);
                }
            }
            let expected_inputs = self.expected_inputs_for(sig.inputs(), sig.output(), expected);
            self.check_args_with(
                span,
                sig.inputs(),
                &expected_inputs,
                &runtime_args,
                sig.c_variadic,
            );
        } else {
            let expected_inputs = self.expected_inputs_for(sig.inputs(), sig.output(), expected);
            self.check_args_with(span, sig.inputs(), &expected_inputs, args, sig.c_variadic);
        }
        by_move.unwrap_or(sig.output())
    }

    /// What the arguments are expected to be, given what the call's result is expected to be
    /// (`Ok(x)` as `Result<&T, E>`: `x` is a `&T`, so a `&mut T` coerces). Only hints: the
    /// unification is undone (rustc's `expected_inputs_for_expected_output`).
    pub(crate) fn expected_inputs_for(
        &self,
        inputs: &[Ty],
        output: Ty,
        expected: Expectation,
    ) -> Vec<Option<Ty>> {
        let Some(h) = expected.only_has_type() else {
            return vec![None; inputs.len()];
        };
        let h = self.resolve(h);
        if h.is_ty_var() || h.has_errors() {
            return vec![None; inputs.len()];
        }
        let formal: Vec<Ty> = inputs.iter().map(|&t| self.resolve(t)).collect();
        self.infcx.probe(|| {
            if self.infcx.unify(output, h).is_err() {
                return vec![None; inputs.len()];
            }
            // `fn(X) -> <?Y as Tr>::Out` is a pointer to a function returning a variable that
            // waits for `?Y`: a closure should know what it is to return.
            let waits = |t: &Ty| matches!(t.kind(), TyKind::FnPtr(sig) if sig.output().has_infer());
            if formal.iter().any(waits) {
                let pending = self.obligations.borrow();
                let projections = pending.iter().map(|o| o.predicate);
                let projections = projections.filter(|p| matches!(p, Predicate::Projection(..)));
                self.solver().solve_now(projections.collect());
            }
            if inputs
                .iter()
                .any(|&t| self.has_unsized_parts(self.resolve(t)))
            {
                return vec![None; inputs.len()];
            }
            formal
                .iter()
                .map(|&t| {
                    let t = self.keep_known(t, self.infcx.resolve_vars(t));
                    // A trait object cannot be the by-value parameter type, but its
                    // Fn signature can still guide a closure before the call result
                    // is unsized (for example Box::new(|| Box::new(value))).
                    (matches!(t.kind(), TyKind::Dynamic(_))
                        || (!t.is_ty_var()
                            && !matches!(
                                t.kind(),
                                TyKind::Slice(_) | TyKind::Str | TyKind::Dynamic(_)
                            )
                            && self.type_is_sized(t)))
                    .then_some(t)
                })
                .collect()
        })
    }

    /// What an expected type says beyond the `formal` one. A variable stays the formal one: that
    /// it was unified with another is undone, and only the formal one is learned about.
    fn keep_known(&self, formal: Ty, expected: Ty) -> Ty {
        if formal == expected || !formal.has_infer() {
            return formal;
        }
        let list = |a: Args, b: Args| -> Args {
            let args = a
                .as_slice()
                .iter()
                .zip(b.as_slice())
                .map(|(&a, &b)| match (a, b) {
                    (GenericArg::Ty(a), GenericArg::Ty(b)) => GenericArg::Ty(self.keep_known(a, b)),
                    _ => b,
                });
            Args::new(&args.collect::<Vec<_>>())
        };
        let types = |a: TyList, b: TyList| -> TyList {
            let types = a.as_slice().iter().zip(b.as_slice());
            TyList::new(
                &types
                    .map(|(&a, &b)| self.keep_known(a, b))
                    .collect::<Vec<_>>(),
            )
        };
        match (*formal.kind(), *expected.kind()) {
            (TyKind::Infer(_), TyKind::Infer(InferTy::TyVar(_))) => formal,
            (TyKind::Infer(a), TyKind::Infer(b))
                if std::mem::discriminant(&a) == std::mem::discriminant(&b) =>
            {
                formal
            }
            (TyKind::Adt(d, a), TyKind::Adt(e, b)) if d == e => Ty::adt(d, list(a, b)),
            (TyKind::Ref(a, _), TyKind::Ref(b, m)) => Ty::reference(self.keep_known(a, b), m),
            (TyKind::RawPtr(a, _), TyKind::RawPtr(b, m)) => Ty::ptr(self.keep_known(a, b), m),
            (TyKind::Array(a, _), TyKind::Array(b, n)) => Ty::array(self.keep_known(a, b), n),
            (TyKind::Slice(a), TyKind::Slice(b)) => Ty::slice(self.keep_known(a, b)),
            (TyKind::Tuple(a), TyKind::Tuple(b)) => Ty::tuple(types(a, b).as_slice()),
            (TyKind::FnPtr(a), TyKind::FnPtr(b)) => Ty::fn_ptr(FnSig {
                inputs_and_output: types(a.inputs_and_output, b.inputs_and_output),
                ..b
            }),
            _ => expected,
        }
    }

    /// Whether a type has an unsized one where only a sized one may be, as the result of
    /// unifying with an expected type can.
    fn has_unsized_parts(&self, t: Ty) -> bool {
        let is_unsized = |t: Ty| {
            matches!(
                t.kind(),
                TyKind::Dynamic(_) | TyKind::Slice(_) | TyKind::Str
            )
        };
        match *t.kind() {
            TyKind::Tuple(ts) => {
                let ts = ts.as_slice();
                ts.iter().rev().skip(1).any(|&t| is_unsized(t))
                    || ts.iter().any(|&t| self.has_unsized_parts(t))
            }
            TyKind::Array(t, _) | TyKind::Slice(t) => is_unsized(t) || self.has_unsized_parts(t),
            TyKind::Ref(t, _) | TyKind::RawPtr(t, _) => self.has_unsized_parts(t),
            TyKind::Adt(def, args) => {
                let tys = || args.as_slice().iter().filter_map(|arg| arg.as_ty());
                tys().any(|t| self.has_unsized_parts(t))
                    || (tys().any(is_unsized)
                        && (self.tcx.predicates_of(def).iter())
                            .any(|p| self.evaluate(p.subst(args)) == crate::traits::Eval::Fails))
            }
            _ => false,
        }
    }

    /// Arguments against parameters; closures last, so the others inform them.
    pub(crate) fn check_args(&self, span: Span, inputs: &[Ty], args: &[ExprId], c_variadic: bool) {
        self.check_args_with(span, inputs, &[], args, c_variadic);
    }

    /// [`Self::check_args`] with expected types for the arguments (see
    /// [`Self::expected_inputs_for`]): an argument coerces to its expected type, which the
    /// parameter's type must then be.
    pub(crate) fn check_args_with(
        &self,
        span: Span,
        inputs: &[Ty],
        expected_inputs: &[Option<Ty>],
        args: &[ExprId],
        c_variadic: bool,
    ) {
        let count_ok = if c_variadic {
            args.len() >= inputs.len()
        } else {
            args.len() == inputs.len()
        };
        if !count_ok {
            let s = |n: usize| if n == 1 { "" } else { "s" };
            self.emit(
                Diag::error(format!(
                    "this function takes {}{} argument{} but {} argument{} {} supplied",
                    if c_variadic { "at least " } else { "" },
                    inputs.len(),
                    s(inputs.len()),
                    args.len(),
                    s(args.len()),
                    if args.len() == 1 { "was" } else { "were" }
                ))
                .code("E0061")
                .span(span, ""),
            );
        }
        for pass in 0..2 {
            // What's known so far decides more of the parameter types (closures need them).
            self.select_where_possible();
            for (i, &a) in args.iter().enumerate() {
                let is_closure = self.is_closure_or_ref(a);
                if (pass == 0) == is_closure {
                    continue;
                }
                match inputs.get(i) {
                    Some(&t) => match expected_inputs.get(i).copied().flatten() {
                        Some(want) if matches!(want.kind(), TyKind::Dynamic(_)) => {
                            let actual = if is_closure
                                || matches!(self.body.expr(a).kind, ExprKind::Closure(_))
                            {
                                self.check_expr_with(a, Expectation::HasType(want))
                            } else {
                                self.check_expr_with(a, Expectation::HasType(t))
                            };
                            // The hint describes the eventual pointee, not the sized
                            // constructor parameter. Keep the concrete closure here.
                            self.demand_coerce(a, actual, t);
                        }
                        Some(want) if want != t => {
                            self.check_expr_coercible_to(a, want);
                            self.demand_eq(self.span(a), self.normalize(t), self.normalize(want));
                        }
                        _ => {
                            let actual = self.check_expr_with(a, Expectation::HasType(t));
                            // The arguments before may leave only one type for this one
                            // (`DefId: HasAttrs<?T>` with a single impl).
                            let t = self.resolve(t);
                            if t.has_infer() {
                                self.select_where_possible();
                            }
                            self.demand_coerce(a, actual, t);
                        }
                    },
                    None => {
                        // C variadic arguments: promoted like C does.
                        let t = self.check_expr(a);
                        let t = self.shallow(t);
                        if matches!(t.kind(), TyKind::Infer(InferTy::IntVar(_))) {
                            let _ = self.infcx.unify(t, Ty::I32);
                        } else if matches!(t.kind(), TyKind::Infer(InferTy::FloatVar(_))) {
                            let _ = self.infcx.unify(t, Ty::F64);
                        }
                    }
                }
            }
        }
    }

    fn is_closure_or_ref(&self, mut e: ExprId) -> bool {
        while let ExprKind::AddrOf(_, _, inner) = self.body.expr(e).kind {
            e = inner;
        }
        // An `async` block is a value like others.
        matches!(self.body.expr(e).kind, ExprKind::Closure(id)
            if self.body.closures[id.index()].kind != hir::ClosureKind::Async)
    }

    /// `offset_of!(T, a.b)`: each field of the path (`Enum, Variant.field` for enums).
    fn check_offset_of(&self, e: ExprId, container: Ty, fields: &[urc_span::Ident]) {
        let mut steps = Vec::with_capacity(fields.len());
        let mut cur = container;
        let mut i = 0;
        while i < fields.len() {
            let name = fields[i];
            let ty = self.structurally_resolve(cur);
            let found = match *ty.kind() {
                TyKind::Adt(d, args) => {
                    let adt = self.tcx.adt_def(d);
                    let (vi, field) = if adt.is_enum() {
                        let vi = adt
                            .variants
                            .iter()
                            .position(|v| self.tcx.hir.name(v.def) == name.name);
                        i += 1;
                        (vi, fields.get(i).copied())
                    } else {
                        (Some(0), Some(name))
                    };
                    match (vi, field) {
                        (Some(vi), Some(f)) => adt.variants[vi]
                            .fields
                            .iter()
                            .position(|fd| fd.name == f.name)
                            .map(|fi| {
                                (
                                    vi as u32,
                                    fi as u32,
                                    self.normalize(adt.variants[vi].fields[fi].ty.subst(args)),
                                )
                            }),
                        _ => None,
                    }
                }
                TyKind::Tuple(ts) => name
                    .name
                    .as_str()
                    .parse::<usize>()
                    .ok()
                    .and_then(|fi| ts.as_slice().get(fi).map(|&t| (0, fi as u32, t))),
                TyKind::Error => return,
                _ => None,
            };
            let Some(step) = found else {
                self.emit(
                    Diag::error(format!(
                        "no field `{}` on type `{}`",
                        name.name,
                        self.resolve(cur)
                    ))
                    .code("E0609")
                    .span(name.span, "unknown field"),
                );
                return;
            };
            cur = step.2;
            steps.push(step);
            i += 1;
        }
        self.r.borrow_mut().offset_of.insert(e, (container, steps));
    }

    // ---------------------------------------------------------------------------------------
    // Places: fields and indexing

    /// Can this body use an inherent associated item?
    pub(crate) fn can_use(&self, item: DefId) -> bool {
        self.ignore_privacy.get() || self.is_visible(self.tcx.hir.item(item).vis)
    }

    pub(crate) fn report_private(&self, item: DefId, span: Span) {
        let kind = match self.tcx.hir.def_kind(item) {
            hir::DefKind::AssocFn => match &self.tcx.hir.item(item).kind {
                hir::ItemKind::Fn(f) if f.sig.has_self => "method",
                _ => "associated function",
            },
            _ => "associated constant",
        };
        self.emit(
            Diag::error(format!("{kind} `{}` is private", self.tcx.hir.name(item)))
                .code("E0624")
                .span(span, format!("private {kind}"))
                .label(
                    self.tcx.hir.item(item).span,
                    format!("private {kind} defined here"),
                ),
        );
    }

    fn is_visible(&self, vis: hir::Vis) -> bool {
        match vis {
            hir::Vis::Public => true,
            hir::Vis::Restricted(m) => {
                let mut cur = Some(self.owner);
                while let Some(c) = cur {
                    if c == m {
                        return true;
                    }
                    cur = self.tcx.hir.parent(c);
                }
                false
            }
        }
    }

    fn check_field(&self, e: ExprId, base: ExprId, name: urc_span::Ident) -> Ty {
        let base_ty = self.check_expr(base);
        let span = self.span(e);
        let steps = self.autoderef_steps(base_ty, span);
        let mut private_field = None;
        for (i, (ty, _)) in steps.iter().enumerate() {
            let ty = self.structurally_resolve(*ty);
            match *ty.kind() {
                TyKind::Adt(d, args) => {
                    let adt = self.tcx.adt_def(d);
                    if adt.is_enum() {
                        continue;
                    }
                    let Some(v) = adt.variants.first() else {
                        continue;
                    };
                    if let Some(idx) = v.fields.iter().position(|f| f.name == name.name) {
                        let field = &v.fields[idx];
                        if !self.is_visible(field.vis) {
                            private_field.get_or_insert(field.span);
                            continue;
                        }
                        let fty = self.normalize(field.ty.subst(args));
                        self.record_autoderef(base, &steps[..=i]);
                        self.r.borrow_mut().field_indices.insert(e, idx);
                        if adt.is_union() && self.union_place.get() != Some(e) {
                            self.require_unsafe(span, "access to union field");
                        }
                        return fty;
                    }
                }
                TyKind::Tuple(ts) => {
                    if let Ok(idx) = name.name.as_str().parse::<usize>()
                        && let Some(&t) = ts.as_slice().get(idx)
                    {
                        self.record_autoderef(base, &steps[..=i]);
                        self.r.borrow_mut().field_indices.insert(e, idx);
                        return t;
                    }
                }
                TyKind::Error => return Ty::ERROR,
                _ => {}
            }
        }
        let bt = self.resolve(base_ty);
        if !bt.has_errors() {
            if bt.has_infer() {
                self.emit(
                    Diag::error("type annotations needed")
                        .code("E0282")
                        .span(self.span(base), "type must be known at this point"),
                );
            } else if let Some(_) = private_field {
                self.emit(
                    Diag::error(format!("field `{name}` of struct is private"))
                        .code("E0616")
                        .span(name.span, "private field"),
                );
            } else {
                self.emit(
                    Diag::error(format!("no field `{name}` on type `{bt}`"))
                        .code("E0609")
                        .span(name.span, "unknown field"),
                );
            }
        }
        Ty::ERROR
    }

    fn check_index(&self, e: ExprId, base: ExprId, idx: ExprId) -> Ty {
        let base_ty = self.check_expr(base);
        let idx_ty = self.check_expr(idx);
        let span = self.span(e);
        let steps = self.autoderef_steps(base_ty, span);
        for (i, (ty, _)) in steps.iter().enumerate() {
            let ty = self.structurally_resolve(*ty);
            // Built-in: arrays and slices by `usize`.
            if let Some(elem) = match *ty.kind() {
                TyKind::Array(t, _) | TyKind::Slice(t) => Some(t),
                _ => None,
            } {
                let it = self.shallow(idx_ty);
                if it == Ty::USIZE || matches!(it.kind(), TyKind::Infer(InferTy::IntVar(_))) {
                    let _ = self.infcx.unify(it, Ty::USIZE);
                    self.record_autoderef(base, &steps[..=i]);
                    return elem;
                }
            }
            // Overloaded: `Index<I>`. Like the argument to a method call,
            // a borrowed index can deref-coerce to the parameter the impl accepts.
            if let Some(index_trait) = self.tcx.lang_item("index")
                && let Some(tr) = self.probe_index(index_trait, ty, idx_ty, span)
            {
                self.demand_coerce(idx, idx_ty, tr.args.ty(1));
                self.record_autoderef(base, &steps[..=i]);
                self.register(Predicate::Trait(tr), span);
                let Some(output) = self
                    .tcx
                    .assoc_item(index_trait, urc_span::sym::Output, false)
                else {
                    return Ty::ERROR;
                };
                let out = Ty::new(TyKind::Alias(
                    AliasKind::Projection,
                    AliasTy {
                        def: output,
                        args: tr.args,
                        index: 0,
                    },
                ));
                if let Some(method) = self.tcx.assoc_item(index_trait, urc_span::sym::index, true) {
                    self.r.borrow_mut().overloaded.insert(
                        e,
                        super::Callee {
                            def: method,
                            args: tr.args,
                        },
                    );
                }
                return self.normalize(out);
            }
            // Arrays index like slices (unsizing).
            if let TyKind::Array(elem, _) = *ty.kind()
                && let Some(index_trait) = self.tcx.lang_item("index")
            {
                let slice = Ty::slice(elem);
                if let Some(tr) = self.probe_index(index_trait, slice, idx_ty, span) {
                    self.demand_coerce(idx, idx_ty, tr.args.ty(1));
                    let mut adj = self.autoderef_adjustments(&steps[..=i]);
                    let r = Ty::reference(ty, Mutability::Not);
                    adj.push(Adjustment {
                        kind: Adjust::Borrow(Mutability::Not),
                        target: r,
                    });
                    adj.push(Adjustment {
                        kind: Adjust::Unsize,
                        target: Ty::reference(slice, Mutability::Not),
                    });
                    adj.push(Adjustment {
                        kind: Adjust::Deref(None),
                        target: slice,
                    });
                    self.add_adjustments(base, adj);
                    self.register(Predicate::Trait(tr), span);
                    let Some(output) =
                        self.tcx
                            .assoc_item(index_trait, urc_span::sym::Output, false)
                    else {
                        return Ty::ERROR;
                    };
                    if let Some(method) =
                        self.tcx.assoc_item(index_trait, urc_span::sym::index, true)
                    {
                        self.r.borrow_mut().overloaded.insert(
                            e,
                            super::Callee {
                                def: method,
                                args: tr.args,
                            },
                        );
                    }
                    let out = Ty::new(TyKind::Alias(
                        AliasKind::Projection,
                        AliasTy {
                            def: output,
                            args: tr.args,
                            index: 0,
                        },
                    ));
                    return self.normalize(out);
                }
            }
        }
        let bt = self.resolve(base_ty);
        if !bt.has_errors() {
            self.emit(
                Diag::error(format!("cannot index into a value of type `{bt}`"))
                    .code("E0608")
                    .span(
                        self.span(idx),
                        format!("index has type `{}`", self.resolve(idx_ty)),
                    ),
            );
        }
        Ty::ERROR
    }

    // ---------------------------------------------------------------------------------------
    // Struct expressions

    fn probe_index(
        &self,
        index_trait: DefId,
        receiver: Ty,
        index: Ty,
        span: Span,
    ) -> Option<TraitRef> {
        let direct = TraitRef::new(index_trait, Args::from_tys(&[receiver, index]));
        if self.evaluate(Predicate::Trait(direct)) != crate::traits::Eval::Fails {
            return Some(direct);
        }
        if !matches!(
            self.shallow(index).kind(),
            TyKind::Ref(..) | TyKind::FnDef(..) | TyKind::Closure(..)
        ) {
            return None;
        }
        // Solving the receiver's Index obligation may give the operand a
        // unique expected type. If the key remains ambiguous (for example
        // String can Borrow both String and str), don't invent a coercion.
        self.infcx.probe(|| {
            let expected = self.next_ty_var(span);
            let goal = TraitRef::new(index_trait, Args::from_tys(&[receiver, expected]));
            self.solver().solve_now(vec![Predicate::Trait(goal)]);
            let expected = self.resolve(expected);
            if expected.has_infer() || !self.can_coerce(index, expected) {
                return None;
            }
            let tr = TraitRef::new(index_trait, Args::from_tys(&[receiver, expected]));
            (self.evaluate(Predicate::Trait(tr)) != crate::traits::Eval::Fails).then_some(tr)
        })
    }

    fn check_struct(
        &self,
        e: ExprId,
        path: &hir::QPath,
        fields: &[hir::ExprField],
        tail: &hir::StructTail,
        expected: Expectation,
    ) -> Ty {
        let span = self.span(e);
        let Some((adt_ty, variant_def, variant_idx)) = self.resolve_struct_path(path, span) else {
            for f in fields {
                self.check_expr(f.expr);
            }
            if let hir::StructTail::Base(b) = tail {
                self.check_expr(*b);
            }
            return Ty::ERROR;
        };
        if let Some(h) = expected.only_has_type() {
            let _ = self
                .infcx
                .probe(|| self.infcx.unify(h, adt_ty).is_ok())
                .then(|| self.infcx.unify(h, adt_ty));
        }
        let TyKind::Adt(adt_def_id, args) = *adt_ty.kind() else {
            return Ty::ERROR;
        };
        for p in self.tcx.predicates_of(adt_def_id).iter() {
            self.register(p.subst(args), span);
        }
        let adt = self.tcx.adt_def(adt_def_id);
        let variant = &adt.variants[variant_idx];
        let mut seen = vec![false; variant.fields.len()];
        let mut indices = Vec::with_capacity(fields.len());
        for f in fields {
            match variant.fields.iter().position(|fd| fd.name == f.name.name) {
                Some(i) => {
                    if seen[i] {
                        self.emit(
                            Diag::error(format!("field `{}` specified more than once", f.name))
                                .code("E0062")
                                .span(f.name.span, "used more than once"),
                        );
                    }
                    seen[i] = true;
                    indices.push(i);
                }
                None => {
                    indices.push(usize::MAX);
                    self.emit(
                        Diag::error(format!(
                            "{} `{}` has no field named `{}`",
                            if adt.is_enum() { "variant" } else { "struct" },
                            self.tcx.def_path(variant.def),
                            f.name
                        ))
                        .code("E0560")
                        .span(f.name.span, "unknown field"),
                    );
                }
            }
        }
        // Pass 1: non-closure fields to constrain type parameters first
        for (f, &i) in fields.iter().zip(&indices) {
            if i != usize::MAX && !self.is_closure_or_ref(f.expr) {
                let fty = self.normalize(variant.fields[i].ty.subst(args));
                let fty = self.instantiate_opaques(fty, self.span(f.expr));
                self.check_expr_coercible_to(f.expr, fty);
            }
        }
        // Pass 2: closures and remaining fields
        for (f, &i) in fields.iter().zip(&indices) {
            if i != usize::MAX && self.is_closure_or_ref(f.expr) {
                let fty = self.normalize(variant.fields[i].ty.subst(args));
                let fty = self.instantiate_opaques(fty, self.span(f.expr));
                self.check_expr_coercible_to(f.expr, fty);
            } else if i == usize::MAX {
                self.check_expr(f.expr);
            }
        }
        match tail {
            hir::StructTail::Base(b) => {
                self.check_expr_coercible_to(*b, adt_ty);
            }
            hir::StructTail::Defaults | hir::StructTail::None => {
                let defaults = matches!(tail, hir::StructTail::Defaults);
                if defaults
                    && !self
                        .tcx
                        .hir
                        .has_feature_for(self.owner, "default_field_values")
                {
                    self.emit(
                        Diag::error("base expression required after `..`")
                            .code("E0797")
                            .span(span, "add a base expression here"),
                    );
                    return adt_ty;
                }
                if !adt.is_union() {
                    let missing: Vec<String> = variant
                        .fields
                        .iter()
                        .enumerate()
                        .filter(|(i, f)| !seen[*i] && !(defaults && f.default.is_some()))
                        .map(|(_, f)| format!("`{}`", f.name))
                        .collect();
                    if !missing.is_empty() {
                        self.emit(
                            Diag::error(format!(
                                "missing field{} {} in initializer of `{}`",
                                if missing.len() == 1 { "" } else { "s" },
                                missing.join(", "),
                                self.tcx.def_path(variant.def)
                            ))
                            .code("E0063")
                            .span(span, ""),
                        );
                    }
                }
            }
        }
        self.r.borrow_mut().struct_fields.insert(e, indices);
        self.r
            .borrow_mut()
            .variants
            .insert(e.0, (variant_def, variant_idx));
        adt_ty
    }

    fn check_await(&self, x: ExprId, span: Span) -> Ty {
        let t = self.check_expr(x);
        // `<T as IntoFuture>::Output`.
        let (Some(into_future), Some(output)) = (
            self.tcx.lang_item("into_future"),
            self.tcx.lang_item("future_output"),
        ) else {
            self.err(
                span,
                "`.await` needs the `IntoFuture` and `Future::Output` lang items",
            );
            return Ty::ERROR;
        };
        let trait_ = self.tcx.assoc_container(into_future).unwrap_or(into_future);
        let tr = TraitRef::new(trait_, Args::from_tys(&[t]));
        self.register(Predicate::Trait(tr), span);
        let fut = self.next_ty_var(span);
        if let Some(into_fut_ty) =
            self.tcx
                .assoc_item(trait_, urc_span::Symbol::intern("IntoFuture"), false)
        {
            let alias = AliasTy {
                def: into_fut_ty,
                args: tr.args,
                index: 0,
            };
            self.register(Predicate::Projection(alias, fut), span);
        }
        let out = Ty::new(TyKind::Alias(
            AliasKind::Projection,
            AliasTy {
                def: output,
                args: Args::from_tys(&[fut]),
                index: 0,
            },
        ));
        self.normalize(out)
    }
}

/// The number of bytes a byte string literal's text decodes to.
fn byte_str_len(text: &str, raw: bool) -> usize {
    if raw {
        return text.len();
    }
    let mut n = 0;
    let b = text.as_bytes();
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'\\' {
            match b.get(i + 1) {
                Some(b'x') => i += 4,
                Some(b'\n') => {
                    i += 2;
                    while i < b.len() && crate::consteval::is_skipped_space(b[i] as char) {
                        i += 1;
                    }
                    continue;
                }
                _ => i += 2,
            }
        } else {
            i += 1;
        }
        n += 1;
    }
    n
}
