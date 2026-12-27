//! Coercions: the implicit conversions at coercion sites (arguments, `let` with a type,
//! returns, struct fields, array elements, branches).

use super::{Adjust, Adjustment, Expectation, FnCtxt};
use crate::infer::TypeError;
use crate::traits::Eval;
use crate::ty::*;
use urc_hir::{ExprId, ExprKind, Mutability};
use urc_span::{Diag, Span};

impl<'a, 'h> FnCtxt<'a, 'h> {
    /// Coerces `e` (of type `from`) to `to`; reports a mismatch if it can't.
    pub(crate) fn demand_coerce(&self, e: ExprId, from: Ty, to: Ty) -> bool {
        match self.try_coerce(e, from, to) {
            Ok(()) => true,
            Err(err) => {
                self.report_mismatch(self.span(e), to, from, err);
                false
            }
        }
    }

    pub(crate) fn try_coerce(&self, e: ExprId, from: Ty, to: Ty) -> Result<(), TypeError> {
        // An unknown source type: let the pending obligations say what it is first
        // (`e.into()` with `E: Into<!>` in scope is `!`, which then coerces), as rustc does.
        if self.shallow(from).is_ty_var() && !self.shallow(to).is_ty_var() {
            self.select_where_possible();
        }
        let from = self.shallow(self.normalize(self.shallow(from)));
        let to = self.shallow(self.normalize(self.shallow(to)));
        if from == to {
            // Shared references are reborrowed too: a closure then captures what they point
            // to, not the variable holding them, and can outlive it. What a block or the branches of an `if` or
            // a `match` end with is already.
            if let TyKind::Ref(inner, m) = *from.kind()
                && !matches!(
                    self.body.exprs[e.0 as usize].kind,
                    ExprKind::If { .. } | ExprKind::Match { .. } | ExprKind::Block { .. }
                )
            {
                self.add_adjustments(
                    e,
                    vec![
                        Adjustment {
                            kind: Adjust::Deref(None),
                            target: inner,
                        },
                        Adjustment {
                            kind: Adjust::Borrow(m),
                            target: to,
                        },
                    ],
                );
            }
            return Ok(());
        }
        if from.is_never() {
            if to.is_ty_var() {
                self.diverging_vars.borrow_mut().push(to);
            }
            self.add_adjustments(
                e,
                vec![Adjustment {
                    kind: Adjust::NeverToAny,
                    target: to,
                }],
            );
            return Ok(());
        }
        if from.is_ty_var() || to.is_ty_var() {
            return self.infcx.unify(from, to);
        }
        if from.has_infer() && self.is_open_pointee(from, to) {
            return self.coerce_open_pointee(e, from, to);
        }
        match (*from.kind(), *to.kind()) {
            (TyKind::Ref(a, m1), TyKind::Ref(b, m2)) => self.coerce_ref(e, from, a, m1, to, b, m2),
            (TyKind::Ref(a, m1), TyKind::RawPtr(b, m2)) => {
                if !self.infcx.mutability_ok(m1, m2) {
                    return Err(TypeError::MutabilityMismatch);
                }
                let r = self.infcx.commit_if_ok(|| self.infcx.unify(a, b));
                if r.is_ok() {
                    self.add_adjustments(
                        e,
                        vec![
                            Adjustment {
                                kind: Adjust::Deref(None),
                                target: a,
                            },
                            Adjustment {
                                kind: Adjust::RawBorrow(m2),
                                target: to,
                            },
                        ],
                    );
                    return Ok(());
                }
                if self.try_unsize(a, b) {
                    let p = Ty::ptr(a, m2);
                    self.add_adjustments(
                        e,
                        vec![
                            Adjustment {
                                kind: Adjust::Deref(None),
                                target: a,
                            },
                            Adjustment {
                                kind: Adjust::RawBorrow(m2),
                                target: p,
                            },
                            Adjustment {
                                kind: Adjust::Unsize,
                                target: to,
                            },
                        ],
                    );
                    return Ok(());
                }
                Err(TypeError::Mismatch(from, to))
            }
            (TyKind::RawPtr(a, m1), TyKind::RawPtr(b, m2)) => {
                if !self.infcx.mutability_ok(m1, m2) {
                    return Err(TypeError::MutabilityMismatch);
                }
                if self.infcx.commit_if_ok(|| self.infcx.unify(a, b)).is_ok() {
                    if m1 != m2 {
                        self.add_adjustments(
                            e,
                            vec![Adjustment {
                                kind: Adjust::MutToConstPointer,
                                target: to,
                            }],
                        );
                    }
                    return Ok(());
                }
                if self.try_unsize(a, b) {
                    self.add_adjustments(
                        e,
                        vec![Adjustment {
                            kind: Adjust::Unsize,
                            target: to,
                        }],
                    );
                    return Ok(());
                }
                Err(TypeError::Mismatch(from, to))
            }
            (TyKind::FnPtr(sig), TyKind::FnPtr(target_sig))
                if !sig.unsafe_ && target_sig.unsafe_ =>
            {
                self.infcx.unify(
                    Ty::fn_ptr(FnSig {
                        unsafe_: true,
                        ..sig
                    }),
                    to,
                )?;
                self.add_adjustments(
                    e,
                    vec![Adjustment {
                        kind: Adjust::SafeToUnsafeFnPointer,
                        target: to,
                    }],
                );
                Ok(())
            }
            (TyKind::FnDef(d, args), TyKind::FnPtr(target_sig)) => {
                let sig = self.normalize_sig(self.tcx.fn_sig(d).subst(args));
                // A safe fn coerces to an `unsafe fn` pointer too.
                let sig_ty = Ty::fn_ptr(FnSig {
                    unsafe_: sig.unsafe_ || target_sig.unsafe_,
                    ..sig
                });
                self.infcx.unify(sig_ty, to)?;
                self.add_adjustments(
                    e,
                    vec![Adjustment {
                        kind: Adjust::ReifyFnPointer,
                        target: to,
                    }],
                );
                Ok(())
            }
            (TyKind::Closure(c, cargs), TyKind::FnPtr(target_sig)) => {
                let Some(sig) = self.closure_sig_now(c, cargs) else {
                    return Err(TypeError::Mismatch(from, to));
                };
                if c.owner == self.owner
                    && c.body == self.body_id.0
                    && super::captures::Visitor::mentions_outside(
                        self,
                        &self.body.closures[c.index as usize],
                    )
                {
                    return Err(TypeError::Mismatch(from, to));
                }
                // A non-capturing closure is a safe fn: an `unsafe fn` pointer takes it too.
                self.infcx.unify(
                    Ty::fn_ptr(FnSig {
                        abi: Abi::Rust,
                        unsafe_: target_sig.unsafe_,
                        ..sig
                    }),
                    to,
                )?;
                self.add_adjustments(
                    e,
                    vec![Adjustment {
                        kind: Adjust::ClosureFnPointer,
                        target: to,
                    }],
                );
                Ok(())
            }
            (TyKind::Adt(d1, _), TyKind::Adt(d2, _)) if d1 == d2 => {
                if self
                    .infcx
                    .commit_if_ok(|| self.infcx.unify(from, to))
                    .is_ok()
                {
                    return Ok(());
                }
                if self.try_coerce_unsized(from, to, self.span(e)) {
                    self.add_adjustments(
                        e,
                        vec![Adjustment {
                            kind: Adjust::Unsize,
                            target: to,
                        }],
                    );
                    return Ok(());
                }
                self.infcx.unify(from, to)
            }
            _ => self.infcx.unify(from, to),
        }
    }

    /// Whether `from` points to a still unknown type that must be sized where `to` has a trait
    /// object. They can't be the same type then, so the one unsizes to the other once known.
    fn is_open_pointee(&self, from: Ty, to: Ty) -> bool {
        let (mut from, mut to) = match (*from.kind(), *to.kind()) {
            (
                TyKind::Ref(a, _) | TyKind::RawPtr(a, _),
                TyKind::Ref(b, _) | TyKind::RawPtr(b, _),
            ) => (a, b),
            (TyKind::Adt(d1, a), TyKind::Adt(d2, b)) if d1 == d2 && !a.as_slice().is_empty() => {
                match (a.as_slice()[0], b.as_slice()[0]) {
                    (GenericArg::Ty(a), GenericArg::Ty(b)) => (a, b),
                    _ => return false,
                }
            }
            _ => return false,
        };
        for _ in 0..64 {
            (from, to) = (self.shallow(from), self.shallow(to));
            match (*from.kind(), *to.kind()) {
                (TyKind::Infer(InferTy::TyVar(_)), TyKind::Dynamic(_)) => {
                    let sized = self.tcx.lang_item("sized");
                    return self.obligations.borrow().iter().any(|o| {
                        matches!(o.predicate, Predicate::Trait(tr)
                            if Some(tr.def) == sized && self.shallow(tr.self_ty()) == from)
                    });
                }
                (TyKind::Adt(d1, a), TyKind::Adt(d2, b)) if d1 == d2 && from.has_infer() => {
                    let adt = self.tcx.adt_def(d1);
                    let Some(last) = (adt.is_struct())
                        .then(|| adt.non_enum_variant().fields.last())
                        .flatten()
                    else {
                        return false;
                    };
                    (from, to) = (last.ty.subst(a), last.ty.subst(b));
                }
                _ => return false,
            }
        }
        false
    }

    fn coerce_open_pointee(&self, e: ExprId, from: Ty, to: Ty) -> Result<(), TypeError> {
        let unsize = |kind| Adjustment { kind, target: to };
        let (lang, args, adjustments) = match (*from.kind(), *to.kind()) {
            (TyKind::Ref(a, m1), TyKind::Ref(b, m2) | TyKind::RawPtr(b, m2)) => {
                if !self.infcx.mutability_ok(m1, m2) {
                    return Err(TypeError::MutabilityMismatch);
                }
                let (borrow, pointer) = match to.kind() {
                    TyKind::Ref(..) => (Adjust::Borrow(m2), Ty::reference(a, m2)),
                    _ => (Adjust::RawBorrow(m2), Ty::ptr(a, m2)),
                };
                let reborrow = vec![
                    Adjustment {
                        kind: Adjust::Deref(None),
                        target: a,
                    },
                    Adjustment {
                        kind: borrow,
                        target: pointer,
                    },
                    unsize(Adjust::Unsize),
                ];
                ("unsize", [a, b], reborrow)
            }
            (TyKind::RawPtr(a, m1), TyKind::RawPtr(b, m2)) => {
                if !self.infcx.mutability_ok(m1, m2) {
                    return Err(TypeError::MutabilityMismatch);
                }
                ("unsize", [a, b], vec![unsize(Adjust::Unsize)])
            }
            (TyKind::Adt(..), TyKind::Adt(..)) => {
                ("coerce_unsized", [from, to], vec![unsize(Adjust::Unsize)])
            }
            _ => return Err(TypeError::Mismatch(from, to)),
        };
        let Some(trait_) = self.tcx.lang_item(lang) else {
            return Err(TypeError::Mismatch(from, to));
        };
        let goal = Predicate::Trait(TraitRef::new(trait_, Args::from_tys(&args)));
        if self.evaluate(goal) == Eval::Fails {
            return self.infcx.unify(from, to);
        }
        self.register(goal, self.span(e));
        self.add_adjustments(e, adjustments);
        Ok(())
    }

    fn coerce_ref(
        &self,
        e: ExprId,
        from: Ty,
        a: Ty,
        m1: Mutability,
        to: Ty,
        b: Ty,
        m2: Mutability,
    ) -> Result<(), TypeError> {
        if !self.infcx.mutability_ok(m1, m2) {
            return Err(TypeError::MutabilityMismatch);
        }
        // `&T` → `&T` (or `&mut T` → `&T`): a reborrow.
        if self.infcx.commit_if_ok(|| self.infcx.unify(a, b)).is_ok() {
            self.add_adjustments(
                e,
                vec![
                    Adjustment {
                        kind: Adjust::Deref(None),
                        target: a,
                    },
                    Adjustment {
                        kind: Adjust::Borrow(m2),
                        target: to,
                    },
                ],
            );
            return Ok(());
        }
        // Unsizing: `&[T; N]` → `&[T]`, `&T` → `&dyn Trait`.
        if self.try_unsize(a, b) {
            let reborrowed = Ty::reference(a, m2);
            self.add_adjustments(
                e,
                vec![
                    Adjustment {
                        kind: Adjust::Deref(None),
                        target: a,
                    },
                    Adjustment {
                        kind: Adjust::Borrow(m2),
                        target: reborrowed,
                    },
                    Adjustment {
                        kind: Adjust::Unsize,
                        target: to,
                    },
                ],
            );
            return Ok(());
        }
        // Deref coercion: `&String` → `&str`, `&Box<T>` → `&T`, `&&T` → `&T`.
        let steps = self.autoderef_steps(a, self.span(e));
        for (i, (step, _)) in steps.iter().enumerate().skip(1) {
            let step = self.shallow(*step);
            if self
                .infcx
                .commit_if_ok(|| self.infcx.unify(step, b))
                .is_ok()
            {
                let mut adj = vec![Adjustment {
                    kind: Adjust::Deref(None),
                    target: a,
                }];
                adj.extend(self.autoderef_adjustments_from(&steps[..=i], m2));
                adj.push(Adjustment {
                    kind: Adjust::Borrow(m2),
                    target: to,
                });
                self.add_adjustments(e, adj);
                return Ok(());
            }
            // A deref step that then unsizes (`&Vec<[T; 2]>`… rare); stop at slices.
            if self.try_unsize(step, b) {
                let mut adj = vec![Adjustment {
                    kind: Adjust::Deref(None),
                    target: a,
                }];
                adj.extend(self.autoderef_adjustments_from(&steps[..=i], m2));
                adj.push(Adjustment {
                    kind: Adjust::Borrow(m2),
                    target: Ty::reference(step, m2),
                });
                adj.push(Adjustment {
                    kind: Adjust::Unsize,
                    target: to,
                });
                self.add_adjustments(e, adj);
                return Ok(());
            }
        }
        Err(TypeError::Mismatch(from, to))
    }

    /// Can `a` unsize to `b` (`[T; N]` to `[T]`, `T` to `dyn Trait`)? Registers the
    /// obligations if so.
    pub(crate) fn try_unsize(&self, a: Ty, b: Ty) -> bool {
        let a = self.shallow(a);
        let b = self.shallow(b);
        if let Some(u) = self.tcx.lang_item("unsize") {
            let pred = Predicate::Trait(TraitRef::new(u, Args::from_tys(&[a, b])));
            if self.evaluate(pred) == Eval::Holds {
                self.register(pred, urc_span::Span::DUMMY);
                return true;
            }
        }
        match (*a.kind(), *b.kind()) {
            (TyKind::Array(t, _), TyKind::Slice(u)) => {
                self.infcx.commit_if_ok(|| self.infcx.unify(t, u)).is_ok()
            }
            // `dyn Tr + Send` → `dyn Tr` (dropping auto traits), `dyn Sub` → `dyn Super`.
            (TyKind::Dynamic(pa), TyKind::Dynamic(pb)) => {
                let autos = |p: PredList| -> Vec<urc_hir::DefId> {
                    p.as_slice()
                        .iter()
                        .filter_map(|x| match *x {
                            ExistentialPredicate::AutoTrait(d) => Some(d),
                            _ => None,
                        })
                        .collect()
                };
                let (from_autos, to_autos) = (autos(pa), autos(pb));
                if !to_autos.iter().all(|d| from_autos.contains(d)) {
                    return false;
                }
                match (pa.principal(), pb.principal()) {
                    (_, None) => true,
                    (None, Some(_)) => false,
                    (Some(_), Some((db, xb))) => {
                        // The target's principal among the source's traits (itself or a
                        // supertrait), with the same arguments.
                        let solver = self.solver();
                        solver.object_traits(a, pa).into_iter().any(|t| {
                            t.def == db
                                && self
                                    .infcx
                                    .commit_if_ok(|| {
                                        self.infcx
                                            .unify_args(Args::new(&t.args.as_slice()[1..]), xb)
                                    })
                                    .is_ok()
                        })
                    }
                }
            }
            (TyKind::Adt(d1, a1), TyKind::Adt(d2, a2)) if d1 == d2 => {
                let adt = self.tcx.adt_def(d1);
                if !adt.is_struct() {
                    return false;
                }
                let v = adt.non_enum_variant();
                let Some(last) = v.fields.last() else {
                    return false;
                };
                let last_from = last.ty.subst(a1);
                let last_to = last.ty.subst(a2);
                for f in &v.fields[..v.fields.len() - 1] {
                    let f1 = f.ty.subst(a1);
                    let f2 = f.ty.subst(a2);
                    if self
                        .infcx
                        .commit_if_ok(|| self.infcx.unify(f1, f2))
                        .is_err()
                    {
                        return false;
                    }
                }
                self.try_unsize(last_from, last_to)
            }
            (_, TyKind::Dynamic(preds)) => {
                if a.is_ty_var() {
                    return false;
                }
                let solver = self.solver();
                let mut traits: Vec<TraitRef> = Vec::new();
                let mut projections: Vec<(AliasTy, Ty)> = Vec::new();
                for p in preds.as_slice() {
                    match *p {
                        ExistentialPredicate::Trait { def, args } => {
                            let mut full = vec![GenericArg::Ty(a)];
                            full.extend_from_slice(args.as_slice());
                            traits.push(TraitRef::new(def, Args::new(&full)));
                        }
                        ExistentialPredicate::AutoTrait(def) => {
                            traits.push(TraitRef::new(def, Args::from_tys(&[a])));
                        }
                        ExistentialPredicate::Projection { def, args, term } => {
                            let mut full = vec![GenericArg::Ty(a)];
                            full.extend_from_slice(args.as_slice());
                            projections.push((
                                AliasTy {
                                    def,
                                    args: Args::new(&full),
                                    index: 0,
                                },
                                term,
                            ));
                        }
                    }
                }
                let ok = traits
                    .iter()
                    .all(|t| solver.evaluate(Predicate::Trait(*t)) != Eval::Fails);
                if ok {
                    for t in traits {
                        self.register(Predicate::Trait(t), urc_span::Span::DUMMY);
                    }
                    let mut proj_preds = Vec::new();
                    for (alias, term) in projections {
                        let p = Predicate::Projection(alias, term);
                        self.register(p, urc_span::Span::DUMMY);
                        proj_preds.push(p);
                    }
                    self.solver().solve_now(proj_preds);
                    self.require_sized(a, urc_span::Span::DUMMY);
                }
                ok
            }
            _ => false,
        }
    }

    /// `Box<T>` → `Box<dyn Trait>` and other smart pointers, through `CoerceUnsized`.
    fn try_coerce_unsized(&self, from: Ty, to: Ty, span: Span) -> bool {
        let from = self.infcx.resolve_vars(from);
        let to = self.infcx.resolve_vars(to);
        let Some(cu) = self.tcx.lang_item("coerce_unsized") else {
            return false;
        };
        let pred = Predicate::Trait(TraitRef::new(cu, Args::from_tys(&[from, to])));
        let eval = self.evaluate(pred);
        if eval == Eval::Holds || (eval == Eval::Ambiguous && to.has_infer() == false) {
            self.register(pred, span);
            return true;
        }
        if self.try_unsize(from, to) {
            return true;
        }
        false
    }

    fn restore_adjustments(&self, e: ExprId, saved: Option<Vec<Adjustment>>) {
        let adjustments = &mut self.r.borrow_mut().adjustments;
        match saved {
            Some(saved) => adjustments.insert(e, saved),
            None => adjustments.remove(&e),
        };
    }

    pub(crate) fn can_coerce(&self, from: Ty, to: Ty) -> bool {
        // Coercion can solve queued obligations. Restore those alongside the
        // inference rollback, so their constraints are applied again for real.
        let e = ExprId(0);
        let saved_adj = self.r.borrow_mut().adjustments.remove(&e);
        let saved_obligations = self.obligations.borrow().clone();
        let saved_diverging = self.diverging_vars.borrow().len();
        let r = self.infcx.probe(|| self.try_coerce(e, from, to));
        self.restore_adjustments(e, saved_adj);
        *self.obligations.borrow_mut() = saved_obligations;
        self.diverging_vars.borrow_mut().truncate(saved_diverging);
        r.is_ok()
    }

    /// The type both `target`, that of the branches so far, and `ty` coerce to; `target` if
    /// there is none.
    fn common_branch_type(&self, target: Ty, ty: Ty) -> Ty {
        if self.shallow(ty).is_never() || self.can_coerce(ty, target) {
            return target;
        }
        if self.can_coerce(target, ty) {
            return ty;
        }
        // Functions, and closures that capture nothing, meet at their pointer type.
        if let (Some(p1), Some(p2)) = (self.fn_item_pointer(target), self.fn_item_pointer(ty))
            && let (p1, p2) = as_unsafe_as_each_other(p1, p2)
            && self.infcx.probe(|| self.infcx.unify(p1, p2)).is_ok()
            && self.can_coerce(target, p1)
            && self.can_coerce(ty, p1)
        {
            return p1;
        }
        target
    }

    pub(crate) fn fn_item_pointer(&self, ty: Ty) -> Option<Ty> {
        match *self.shallow(ty).kind() {
            TyKind::FnDef(def, args) => Some(Ty::fn_ptr(
                self.normalize_sig(self.tcx.fn_sig(def).subst(args)),
            )),
            TyKind::Closure(c, args) => {
                let sig = FnSig {
                    abi: Abi::Rust,
                    ..self.closure_sig_now(c, args)?
                };
                Some(Ty::fn_ptr(sig))
            }
            _ => None,
        }
    }

    /// Between arms: what this one's type says about those before it, for checking the next.
    /// The coercions themselves are decided when all are known.
    pub(crate) fn merge_branch(&self, merged: &mut Option<Ty>, ty: Ty) {
        if self.shallow(ty).is_never() {
            return;
        }
        *merged = Some(match *merged {
            None => ty,
            Some(target) => {
                let common = self.common_branch_type(target, ty);
                // Only for what it infers.
                let e = ExprId(0);
                let saved = self.r.borrow_mut().adjustments.remove(&e);
                for from in [ty, target] {
                    if from != common {
                        let _ = self.infcx.commit_if_ok(|| self.try_coerce(e, from, common));
                    }
                }
                self.restore_adjustments(e, saved);
                common
            }
        });
    }

    /// The common type of branches (`if`/`else`, `match` arms).
    pub(crate) fn coerce_branches(
        &self,
        branches: &[(ExprId, Ty)],
        expected: Expectation,
        span: Span,
    ) -> Ty {
        if let Some(t) = expected.only_has_type()
            && !self.shallow(t).is_ty_var()
        {
            for &(e, ty) in branches {
                self.demand_coerce(e, ty, t);
            }
            return t;
        }
        let target = branches
            .iter()
            .map(|&(_, t)| t)
            .find(|&t| !self.shallow(t).is_never());
        let Some(mut target) = target else {
            return Ty::NEVER;
        };
        for &(_, ty) in branches {
            target = self.common_branch_type(target, ty);
        }
        for &(e, ty) in branches {
            if self.try_coerce(e, ty, target).is_err() {
                let (t1, t2) = (self.resolve(target), self.resolve(ty));
                if !t1.has_errors() && !t2.has_errors() {
                    self.emit(
                        Diag::error("`if` and `else` (or `match` arms) have incompatible types")
                            .code("E0308")
                            .span(self.span(e), format!("expected `{t1}`, found `{t2}`"))
                            .label(span, ""),
                    );
                }
            }
        }
        target
    }
}

/// Two function pointer types, both `unsafe` if one is: a safe function serves as an unsafe one.
fn as_unsafe_as_each_other(a: Ty, b: Ty) -> (Ty, Ty) {
    match (*a.kind(), *b.kind()) {
        (TyKind::FnPtr(x), TyKind::FnPtr(y)) if x.unsafe_ != y.unsafe_ => {
            let make = |sig| {
                Ty::fn_ptr(FnSig {
                    unsafe_: true,
                    ..sig
                })
            };
            (make(x), make(y))
        }
        _ => (a, b),
    }
}
