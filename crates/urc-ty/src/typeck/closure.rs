//! Closures: signatures (from annotations and from what's expected), captures, kinds; and
//! calls through the `Fn*` traits.

use super::{Adjust, Adjustment, Callee, ClosureResult, Expectation, FnCtxt};
use crate::collect::ClosureKind;
use crate::traits::{Eval, closure_kind_ty};
use crate::ty::*;
use urc_hir as hir;
use urc_hir::{ClosureId, ExprId, ExprKind, LocalId, Mutability};
use urc_span::FxHashSet;

impl<'a, 'h> FnCtxt<'a, 'h> {
    pub(crate) fn closure_ref(&self, id: ClosureId) -> ClosureRef {
        ClosureRef {
            owner: self.owner,
            body: self.body_id.0,
            index: id.0,
            by_move: false,
        }
    }

    /// Calling this closure directly consumes it. A generator closure that lends its
    /// environment only implements `FnOnce`; async ones have `AsyncFn` for lending.
    pub(crate) fn call_by_move(&self, c: ClosureRef, args: Args) -> Option<Ty> {
        let coroutine = self.solver().by_move_output(c, args)?;
        matches!(*coroutine.kind(), TyKind::Coroutine(inner, _)
            if self.tcx.coroutine_kind(inner) == hir::ClosureKind::Gen)
        .then_some(coroutine)
    }

    pub(crate) fn closure_sig_now(&self, c: ClosureRef, args: Args) -> Option<FnSig> {
        if c.owner == self.owner && c.body == self.body_id.0 {
            return self
                .closure_info
                .borrow()
                .get(c.index as usize)
                .and_then(|x| x.map(|(s, _, _)| s));
        }
        crate::traits::closure_sig_from_args(args)
    }

    pub(crate) fn check_closure(&self, e: ExprId, id: ClosureId, expected: Expectation) -> Ty {
        let data = &self.body.closures[id.index()];
        let span = self.span(e);
        let pending_before = self.obligations.borrow().len();
        let awaited = self.awaited_output.take();
        let (exp_inputs, exp_output) = self.deduce_closure_sig(expected, data.params.len());
        let wanted = self.deduce_closure_kind(expected);
        self.wanted_kinds
            .borrow_mut()
            .extend(wanted.map(|kind| (id.index(), kind)));
        // A projected input such as Map<I, F>::Item can introduce a new
        // variable constrained by F's output. Resolve that constraint before
        // the closure body can infer a different type from a coercion.
        if self.obligations.borrow().len() > pending_before {
            self.select_where_possible();
        }
        let exp_output = if data.kind == hir::ClosureKind::Async {
            expected
                .only_has_type()
                .map(|ty| self.shallow(ty))
                .and_then(|ty| match *ty.kind() {
                    TyKind::Dynamic(predicates) => {
                        let output = self.tcx.lang_item("future_output")?;
                        predicates
                            .as_slice()
                            .iter()
                            .find_map(|predicate| match *predicate {
                                ExistentialPredicate::Projection { def, term, .. }
                                    if def == output =>
                                {
                                    Some(self.normalize(term))
                                }
                                _ => None,
                            })
                    }
                    _ => None,
                })
                .or(exp_output)
                .or(awaited.filter(|_| data.of_closure))
        } else {
            exp_output
        };
        let inputs: Vec<Ty> = data
            .params
            .iter()
            .enumerate()
            .map(|(i, (_, ty))| {
                let expected = exp_inputs.as_ref().and_then(|v| v.get(i).copied());
                if let Some(t) = ty {
                    let input = self.lower_ty(t);
                    if input.has_infer()
                        && let Some(expected) = expected
                    {
                        self.demand_eq(span, expected, input);
                    }
                    input
                } else {
                    expected.unwrap_or_else(|| self.next_ty_var(span))
                }
            })
            .collect();
        let output = match &data.ret {
            Some(t) => self.lower_ty(t),
            // `FnOnce::Output` of a coroutine closure can differ from what its body returns.
            None if self.is_coroutine_closure(id) => self.next_ty_var(span),
            None => exp_output.unwrap_or_else(|| self.next_ty_var(span)),
        };
        if data.ret.is_some()
            && let Some(expected_output) = exp_output
        {
            // A fold's accumulator is both an input and the closure's output.
            // Constrain that shared type before checking the closure body.
            self.demand_eq(span, expected_output, output);
        }
        // A generator's body returns nothing: `output` is what it yields.
        let is_gen = data.kind == hir::ClosureKind::Gen;
        let body_ty = if is_gen { Ty::UNIT } else { output };
        // `async` blocks and closures produce a future; their body's value is its output.
        let is_coroutine = data.kind != hir::ClosureKind::Closure;
        let sig = FnSig::new(&inputs, output, false, false, Abi::Rust);
        let kind_var = self.next_ty_var(span);
        let upvars_var = self.next_ty_var(span);
        let mut args = self.tcx.identity_args(self.owner).as_slice().to_vec();
        args.push(GenericArg::Ty(kind_var));
        args.push(GenericArg::Ty(Ty::fn_ptr(sig)));
        args.push(GenericArg::Ty(upvars_var));
        let cref = self.closure_ref(id);
        let ty = if is_coroutine {
            Ty::new(TyKind::Coroutine(cref, Args::new(&args)))
        } else {
            Ty::new(TyKind::Closure(cref, Args::new(&args)))
        };
        self.closure_info.borrow_mut()[id.index()] = Some((sig, None, ty));
        for (i, (pat, _)) in data.params.iter().enumerate() {
            self.check_pat_top(*pat, inputs[i], true);
        }
        self.ret_tys.borrow_mut().push(body_ty);
        let yields = self.yield_ty.replace(is_gen.then_some(output));
        let saved = self.diverges.replace(false);
        if !self.is_coroutine_closure(id) {
            self.awaited_output.set(None);
        }
        self.check_expr_coercible_to(data.body, body_ty);
        self.diverges.set(saved);
        self.ret_tys.borrow_mut().pop();
        self.yield_ty.set(yields);
        // Whether it lends decides what it returns.
        self.analyze_closure(id.index(), data.of_closure || self.is_coroutine_closure(id));
        ty
    }

    fn is_coroutine_closure(&self, id: ClosureId) -> bool {
        id.0.checked_sub(1).is_some_and(|inner| {
            matches!(self.body.expr(self.body.closures[id.index()].body).kind,
                ExprKind::Closure(body) if body.0 == inner && self.body.closures[body.index()].of_closure)
        })
    }

    /// What a trait bound says about its type beyond the bound itself.
    fn implied_by(&self, bound: TraitRef) -> Vec<Predicate> {
        let mut implied = vec![Predicate::Trait(bound)];
        crate::traits::elaborate(self.tcx, &mut implied);
        implied.split_off(1)
    }

    /// What the context says about a closure's signature: an expected `fn` pointer type, or
    /// `Fn*` bounds pending on the expected type variable.
    fn deduce_closure_sig(&self, expected: Expectation, n: usize) -> (Option<Vec<Ty>>, Option<Ty>) {
        // A cast says it, too: `(|v| v.0) as fn(V) -> u8`.
        let Some(t) = expected.hint() else {
            return (None, None);
        };
        let mut t = self.shallow(t);
        while let TyKind::Ref(inner, _) | TyKind::RawPtr(inner, _) = *t.kind() {
            t = self.shallow(inner);
        }
        if let TyKind::FnPtr(sig) = *t.kind() {
            let sig = self.normalize_sig(sig);
            return (Some(sig.inputs().to_vec()), Some(sig.output()));
        }
        if let TyKind::Dynamic(preds) = *t.kind() {
            let mut inputs = None;
            let mut output = None;
            let fn_once_output = self.tcx.lang_item("fn_once_output");
            let mut all = preds.as_slice().to_vec();
            for p in preds.as_slice() {
                // `dyn Handler`, where `trait Handler: Fn(u8)`.
                if let ExistentialPredicate::Trait { def, args } = *p
                    && self.tcx.fn_trait_kind(def).is_none()
                {
                    let object = [GenericArg::Ty(t)]
                        .into_iter()
                        .chain(args.as_slice().iter().copied());
                    let object = TraitRef::new(def, Args::new(&object.collect::<Vec<_>>()));
                    all.extend(self.implied_by(object).into_iter().filter_map(|p| match p {
                        Predicate::Trait(tr) => Some(ExistentialPredicate::Trait {
                            def: tr.def,
                            args: Args::new(&tr.args.as_slice()[1..]),
                        }),
                        Predicate::Projection(alias, term) => {
                            Some(ExistentialPredicate::Projection {
                                def: alias.def,
                                args: Args::new(&alias.args.as_slice()[1..]),
                                term,
                            })
                        }
                        _ => None,
                    }));
                }
            }
            for p in &all {
                match *p {
                    ExistentialPredicate::Trait { def, args }
                        if self.tcx.fn_trait_kind(def).is_some() =>
                    {
                        if let Some(GenericArg::Ty(arg_t)) = args.get(0) {
                            let arg_t = self.shallow(arg_t);
                            let fields = arg_t.tuple_fields();
                            if fields.len() == n || (n == 0 && arg_t.is_unit()) {
                                inputs = Some(fields.to_vec());
                            }
                        }
                    }
                    ExistentialPredicate::Projection { def, term, .. }
                        if Some(def) == fn_once_output =>
                    {
                        output = Some(self.shallow(term));
                    }
                    _ => {}
                }
            }
            if inputs.is_some() || output.is_some() {
                let inputs = inputs.map(|v| v.into_iter().map(|t| self.normalize(t)).collect());
                return (inputs, output.map(|t| self.normalize(t)));
            }
        }
        if !t.is_ty_var() {
            return (None, None);
        }
        let mut inputs = None;
        let mut output = None;
        let fn_once_output = self.tcx.lang_item("fn_once_output");
        let async_output = self.tcx.lang_item("async_fn_once_output");
        let is_t = |ty: Ty| {
            let ty = self.shallow(ty);
            ty == t || matches!(*ty.kind(), TyKind::Ref(inner, _) if self.shallow(inner) == t)
        };
        // `F: Handler`, where `trait Handler: Fn(u8)`, says as much as `F: Fn(u8)`.
        let mut predicates = Vec::new();
        for obligation in self.obligations.borrow().iter() {
            predicates.push(obligation.predicate);
            if let Predicate::Trait(tr) = obligation.predicate
                && self.tcx.fn_trait_kind(tr.def).is_none()
                && self.tcx.async_fn_trait_kind(tr.def).is_none()
                && is_t(tr.self_ty())
            {
                predicates.extend(self.implied_by(tr));
            }
        }
        for predicate in &predicates {
            match predicate {
                Predicate::Trait(tr)
                    if self.tcx.fn_trait_kind(tr.def).is_some()
                        || self.tcx.async_fn_trait_kind(tr.def).is_some() =>
                {
                    if is_t(tr.self_ty())
                        && let Some(GenericArg::Ty(args)) = tr.args.get(1)
                    {
                        let args = self.shallow(args);
                        let fields = args.tuple_fields();
                        // `F: Fn(u32) + Fn(<F as Tr>::Out)`: the one that is known says it.
                        let open = |ty: &Ty| self.resolve(*ty).has_infer();
                        let worse = inputs.is_some() && fields.iter().any(open);
                        if (fields.len() == n || (n == 0 && args.is_unit())) && !worse {
                            inputs = Some(fields.to_vec());
                        }
                    }
                }
                Predicate::Projection(alias, ty)
                    if Some(alias.def) == fn_once_output
                        || async_output.is_some() && Some(alias.def) == async_output =>
                {
                    let matches_t = alias.args.get(0).and_then(|a| a.as_ty()).is_some_and(is_t);
                    if matches_t && Some(alias.def) == fn_once_output {
                        output = Some(self.shallow(*ty));
                    } else if matches_t {
                        // What the coroutine evaluates to, for the closure's body.
                        self.awaited_output.set(Some(self.shallow(*ty)));
                    }
                }
                _ => {}
            }
        }
        // `FnMut(B, I::Item)`: with `I: Iterator<Item = u32>` in scope, the closure takes a `u32`.
        let inputs = inputs.map(|v| v.into_iter().map(|t| self.normalize(t)).collect());
        (inputs, output.map(|t| self.normalize(t)))
    }

    /// The least that what a closure is for asks of it.
    fn deduce_closure_kind(&self, expected: Expectation) -> Option<ClosureKind> {
        let mut t = self.shallow(expected.hint()?);
        while let TyKind::Ref(inner, _) | TyKind::RawPtr(inner, _) = *t.kind() {
            t = self.shallow(inner);
        }
        if let TyKind::Dynamic(predicates) = *t.kind() {
            let kinds = predicates.as_slice().iter().filter_map(|p| match *p {
                ExistentialPredicate::Trait { def, .. } => self.tcx.fn_trait_kind(def),
                _ => None,
            });
            return kinds.min();
        }
        if !t.is_ty_var() {
            return None;
        }
        let mut wanted = None;
        for obligation in self.obligations.borrow().iter() {
            let Predicate::Trait(bound) = obligation.predicate else {
                continue;
            };
            if self.shallow(bound.self_ty()) != t {
                // For a `&F` it can be anything.
                if matches!(*self.shallow(bound.self_ty()).kind(),
                    TyKind::Ref(inner, _) if self.shallow(inner) == t)
                {
                    return None;
                }
                continue;
            }
            let kind = match self.tcx.fn_trait_kind(bound.def) {
                Some(kind) => Some(kind),
                None => {
                    let implied = self.implied_by(bound);
                    let kinds = implied.into_iter().filter_map(|p| match p {
                        Predicate::Trait(of) if of.self_ty() == bound.self_ty() => {
                            self.tcx.fn_trait_kind(of.def)
                        }
                        _ => None,
                    });
                    kinds.min()
                }
            };
            wanted = match (wanted, kind) {
                (Some(a), Some(b)) => Some(std::cmp::min(a, b)),
                (a, b) => a.or(b),
            };
        }
        wanted
    }

    /// `f(args)` where `f` isn't a function: a closure behind references, or a type
    /// implementing `Fn*` (`Box<dyn Fn(u8)>`, a generic `F: FnMut()`).
    pub(crate) fn check_overloaded_call(
        &self,
        e: ExprId,
        f: ExprId,
        callee_ty: Ty,
        args: &[ExprId],
    ) -> Option<Ty> {
        let span = self.span(e);
        let steps = self.autoderef_steps(callee_ty, span);
        for (i, (step, _)) in steps.iter().enumerate() {
            let st = self.structurally_resolve(*step);
            let direct = match *st.kind() {
                TyKind::Closure(c, a) => self.closure_sig_now(c, a),
                TyKind::FnDef(d, a) => Some(self.normalize_sig(self.tcx.fn_sig(d).subst(a))),
                TyKind::FnPtr(sig) => Some(sig),
                _ => None,
            };
            if let Some(sig) = direct {
                match *st.kind() {
                    TyKind::FnDef(d, _) if sig.unsafe_ => self.require_unsafe_call(d, span),
                    _ if sig.unsafe_ => self.require_unsafe(span, "call to unsafe function"),
                    _ => {}
                }
                self.record_autoderef(f, &steps[..=i]);
                self.check_args(span, sig.inputs(), args, sig.c_variadic);
                if let TyKind::Closure(c, a) = *st.kind()
                    && let Some(output) = self.call_by_move(c, a)
                {
                    return Some(output);
                }
                return Some(sig.output());
            }
            // `&F: Fn` also holds, but calling through it would borrow (and have closures
            // capture) the reference instead of what it points to.
            if i == 0 && matches!(st.kind(), TyKind::Ref(..)) {
                continue;
            }
            for (lang, method) in [
                ("fn", "call"),
                ("fn_mut", "call_mut"),
                ("fn_once", "call_once"),
                ("async_fn", "async_call"),
                ("async_fn_mut", "async_call_mut"),
                ("async_fn_once", "async_call_once"),
            ] {
                let Some(trait_) = self.tcx.lang_item(lang) else {
                    continue;
                };
                let tuple = self.next_ty_var(span);
                let tr = TraitRef::new(trait_, Args::from_tys(&[st, tuple]));
                if self.evaluate(Predicate::Trait(tr)) == Eval::Fails {
                    continue;
                }
                // Commit: select to learn the argument tuple.
                let solver = self.solver();
                let _ = self.infcx.commit_if_ok(|| match solver.select(tr) {
                    crate::traits::SelectResult::Ok(sel) => {
                        for n in sel.nested {
                            self.register(n, span);
                            if let Predicate::Trait(nested_tr) = n {
                                let _ = solver.select(nested_tr);
                            }
                        }
                        Ok(())
                    }
                    _ => Err(()),
                });
                self.register(Predicate::Trait(tr), span);
                let mut adj = self.autoderef_adjustments(&steps[..=i]);
                if !matches!(lang, "fn_once" | "async_fn_once") {
                    let m = if matches!(lang, "fn_mut" | "async_fn_mut") {
                        Mutability::Mut
                    } else {
                        Mutability::Not
                    };
                    adj.push(Adjustment {
                        kind: Adjust::Borrow(m),
                        target: Ty::reference(st, m),
                    });
                }
                self.add_adjustments(f, adj);
                if let Some(m) = self
                    .tcx
                    .assoc_item(trait_, urc_span::Symbol::intern(method), true)
                {
                    self.r.borrow_mut().overloaded.insert(
                        e,
                        Callee {
                            def: m,
                            args: tr.args,
                        },
                    );
                }
                let inputs: Vec<Ty> = self.shallow(tuple).tuple_fields().to_vec();
                if self.shallow(tuple).is_ty_var() {
                    let tys: Vec<Ty> = args.iter().map(|&a| self.check_expr(a)).collect();
                    let _ = self.infcx.unify(tuple, Ty::tuple(&tys));
                } else {
                    self.check_args(span, &inputs, args, false);
                }
                let output = self.tcx.lang_item(match lang {
                    "async_fn" | "async_fn_mut" => "call_ref_future",
                    "async_fn_once" => "call_once_future",
                    _ => "fn_once_output",
                })?;
                let out = Ty::new(TyKind::Alias(
                    AliasKind::Projection,
                    AliasTy {
                        def: output,
                        args: Args::from_tys(&[st, tuple]),
                        index: 0,
                    },
                ));
                return Some(self.normalize(out));
            }
        }
        None
    }

    /// After the body is checked: what each closure captures and how, its kind, and its
    /// type's final arguments. See `analyze_closure` for `force`.
    pub(crate) fn analyze_closures(&self, force: bool) {
        for i in 0..self.body.closures.len() {
            self.analyze_closure(i, force);
        }
    }

    /// Unless `force`d, a closure is left alone while a type that decides what it captures
    /// is unknown.
    pub(crate) fn analyze_closure(&self, i: usize, force: bool) {
        if self.r.borrow().closures.get(i).is_some_and(|c| c.is_some()) {
            return;
        }
        let Some((sig, _, ty)) = self.closure_info.borrow().get(i).copied().flatten() else {
            return;
        };
        let c = &self.body.closures[i];
        let Some(mut captures) = super::captures::Visitor::run(self, c, force) else {
            return;
        };
        if let Some(&wanted) = self.wanted_kinds.borrow().get(&i) {
            captures.kind = captures.kind.max(wanted);
        }
        self.closure_info.borrow_mut()[i] = Some((sig, Some(captures.kind), ty));
        self.r.borrow_mut().closures[i] = Some(ClosureResult {
            kind: captures.kind,
            sig,
            upvars: captures.upvars,
            mentioned: captures.mentioned,
            ty,
        });
        self.record_closure(i);
        if self.infcx.in_probe() {
            self.unrecorded_closures.borrow_mut().push(i);
        }
    }

    /// Records the closures analyzed in probes since the last time.
    pub(super) fn record_closures(&self) {
        if !self.infcx.in_probe() {
            for i in self.unrecorded_closures.take() {
                self.record_closure(i);
            }
        }
    }

    /// Puts what an analyzed closure captures, and its kind, in its type's arguments.
    fn record_closure(&self, i: usize) {
        let Some(ClosureResult {
            kind, upvars, ty, ..
        }) = self.r.borrow().closures[i].clone()
        else {
            return;
        };
        let c = &self.body.closures[i];
        let upvar_tys: Vec<Ty> = upvars.iter().map(|u| u.field_ty(u.kind)).collect();
        if let TyKind::Closure(_, args) | TyKind::Coroutine(_, args) = *ty.kind() {
            let s = args.as_slice();
            let n = s.len();
            // A lending coroutine's kind isn't needed; its place holds the captures of the
            // by-move version (see `ClosureRef::by_move`).
            let lends = c.lent && upvars.iter().any(|u| u.by_move_kind() != u.kind);
            let kind_ty = if lends {
                let owned = upvars.iter().map(|u| u.field_ty(u.by_move_kind()));
                Ty::tuple(&owned.collect::<Vec<_>>())
            } else {
                closure_kind_ty(kind)
            };
            let _ = self.infcx.unify(s[n - 3].expect_ty(), kind_ty);
            let _ = self
                .infcx
                .unify(s[n - 1].expect_ty(), Ty::tuple(&upvar_tys));
        }
    }

    pub(super) fn is_copy(&self, t: Ty) -> bool {
        self.evaluate_copy(t) == Eval::Holds
    }

    pub(super) fn evaluate_copy(&self, t: Ty) -> Eval {
        let Some(copy) = self.tcx.lang_item("copy") else {
            return match t.is_scalar() || matches!(t.kind(), TyKind::Ref(_, Mutability::Not)) {
                true => Eval::Holds,
                false => Eval::Fails,
            };
        };
        self.evaluate(Predicate::Trait(TraitRef::new(copy, Args::from_tys(&[t]))))
    }

    pub(super) fn collect_bindings(&self, p: hir::PatId, out: &mut FxHashSet<LocalId>) {
        match &self.body.pat(p).kind {
            hir::PatKind::Binding { local, sub, .. } => {
                out.insert(*local);
                if let Some(s) = sub {
                    self.collect_bindings(*s, out);
                }
            }
            hir::PatKind::Struct { fields, .. } => fields
                .iter()
                .for_each(|f| self.collect_bindings(f.pat, out)),
            hir::PatKind::TupleStruct { pats, .. }
            | hir::PatKind::Tuple { pats, .. }
            | hir::PatKind::Or(pats) => pats.iter().for_each(|&s| self.collect_bindings(s, out)),
            hir::PatKind::Box(s) | hir::PatKind::Deref(s) | hir::PatKind::Ref(s, _) => {
                self.collect_bindings(*s, out)
            }
            hir::PatKind::Slice {
                before,
                rest,
                after,
                ..
            } => {
                before
                    .iter()
                    .chain(after)
                    .for_each(|&s| self.collect_bindings(s, out));
                if let Some(r) = rest {
                    self.collect_bindings(*r, out);
                }
            }
            _ => {}
        }
    }
}

/// The sub-expressions of an expression (for walks that don't care about the kind).
pub(crate) fn expr_children(kind: &ExprKind) -> Vec<ExprId> {
    match kind {
        ExprKind::Lit(_)
        | ExprKind::Path(_)
        | ExprKind::Continue { .. }
        | ExprKind::Closure(_)
        | ExprKind::OffsetOf(..)
        | ExprKind::Err => Vec::new(),
        ExprKind::InlineAsm(asm) => asm.operands.iter().flat_map(|o| o.kind.exprs()).collect(),
        ExprKind::Call(f, args) => std::iter::once(*f).chain(args.iter().copied()).collect(),
        ExprKind::MethodCall { receiver, args, .. } => std::iter::once(*receiver)
            .chain(args.iter().copied())
            .collect(),
        ExprKind::Binary(_, a, b)
        | ExprKind::Assign(a, b)
        | ExprKind::AssignOp(_, a, b)
        | ExprKind::Index(a, b, _) => vec![*a, *b],
        ExprKind::Unary(_, a)
        | ExprKind::Cast(a, _)
        | ExprKind::Type(a, _)
        | ExprKind::AddrOf(_, _, a)
        | ExprKind::Field(a, _)
        | ExprKind::ConstBlock(a)
        | ExprKind::Await(a)
        | ExprKind::Become(a) => vec![*a],
        ExprKind::Repeat(a, _) => vec![*a],
        ExprKind::Tuple(es) | ExprKind::Array(es) => es.clone(),
        ExprKind::Struct { fields, tail, .. } => {
            let mut v: Vec<ExprId> = fields.iter().map(|f| f.expr).collect();
            if let hir::StructTail::Base(b) = tail {
                v.push(*b);
            }
            v
        }
        ExprKind::If { cond, then, els } => {
            let mut v = vec![*cond, *then];
            v.extend(els);
            v
        }
        ExprKind::Let { init, .. } => vec![*init],
        ExprKind::Loop { body, .. } | ExprKind::Block(body, _) => block_children(body),
        ExprKind::Match {
            scrutinee, arms, ..
        } => {
            let mut v = vec![*scrutinee];
            for a in arms {
                v.extend(a.guard);
                v.push(a.body);
            }
            v
        }
        ExprKind::Break { value, .. } | ExprKind::Return(value) | ExprKind::Yield(value) => {
            value.iter().copied().collect()
        }
        ExprKind::FormatArgs(f) => f.args.clone(),
    }
}

pub(crate) fn block_children(b: &hir::Block) -> Vec<ExprId> {
    let mut v = Vec::new();
    for s in &b.stmts {
        match &s.kind {
            hir::StmtKind::Let { init, .. } => v.extend(init),
            hir::StmtKind::Expr(e) => v.push(*e),
        }
    }
    v.extend(b.tail);
    v
}
