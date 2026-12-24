//! Closures: signatures (from annotations and from what's expected), captures, kinds; and
//! calls through the `Fn*` traits.

use super::{Adjust, Adjustment, Callee, CaptureKind, ClosureResult, Expectation, FnCtxt, Upvar};
use crate::collect::ClosureKind;
use crate::traits::{ClosureInfo, Eval, closure_kind_ty};
use crate::ty::*;
use urc_hir as hir;
use urc_hir::{ClosureId, ExprId, ExprKind, LocalId, Mutability, Res};
use urc_span::{FxHashMap, FxHashSet, Span};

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
        self.analyze_closure(id.index());
        ty
    }

    fn is_coroutine_closure(&self, id: ClosureId) -> bool {
        id.0.checked_sub(1).is_some_and(|inner| {
            matches!(self.body.expr(self.body.closures[id.index()].body).kind,
                ExprKind::Closure(body) if body.0 == inner && self.body.closures[body.index()].of_closure)
        })
    }

    /// What the context says about a closure's signature: an expected `fn` pointer type, or
    /// `Fn*` bounds pending on the expected type variable.
    fn deduce_closure_sig(&self, expected: Expectation, n: usize) -> (Option<Vec<Ty>>, Option<Ty>) {
        let Some(t) = expected.only_has_type() else {
            return (None, None);
        };
        let mut t = self.shallow(t);
        while let TyKind::Ref(inner, _) | TyKind::RawPtr(inner, _) = *t.kind() {
            t = self.shallow(inner);
        }
        if let TyKind::FnPtr(sig) = *t.kind() {
            return (Some(sig.inputs().to_vec()), Some(sig.output()));
        }
        if let TyKind::Dynamic(preds) = *t.kind() {
            let mut inputs = None;
            let mut output = None;
            let fn_once_output = self.tcx.lang_item("fn_once_output");
            for p in preds.as_slice() {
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
        for (p, _) in self.obligations.borrow().iter() {
            match p {
                Predicate::Trait(tr)
                    if self.tcx.fn_trait_kind(tr.def).is_some()
                        || self.tcx.async_fn_trait_kind(tr.def).is_some() =>
                {
                    let self_ty = self.shallow(tr.self_ty());
                    let matches_t = self_ty == t
                        || match *self_ty.kind() {
                            TyKind::Ref(inner, _) => self.shallow(inner) == t,
                            _ => false,
                        };
                    if matches_t && let Some(GenericArg::Ty(args)) = tr.args.get(1) {
                        let args = self.shallow(args);
                        let fields = args.tuple_fields();
                        if fields.len() == n || (n == 0 && args.is_unit()) {
                            inputs = Some(fields.to_vec());
                        }
                    }
                }
                Predicate::Projection(alias, ty)
                    if Some(alias.def) == fn_once_output
                        || async_output.is_some() && Some(alias.def) == async_output =>
                {
                    let self_ty = alias
                        .args
                        .get(0)
                        .and_then(|a| a.as_ty())
                        .map(|s| self.shallow(s));
                    let matches_t = self_ty == Some(t)
                        || match self_ty.and_then(|st| match *st.kind() {
                            TyKind::Ref(inner, _) => Some(self.shallow(inner)),
                            _ => None,
                        }) {
                            Some(inner) => inner == t,
                            None => false,
                        };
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
                self.record_autoderef(f, &steps[..=i]);
                self.check_args(span, sig.inputs(), args, sig.c_variadic);
                if let TyKind::Closure(c, a) = *st.kind()
                    && let Some(output) = self.call_by_move(c, a)
                {
                    return Some(output);
                }
                return Some(sig.output());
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
    /// type's final arguments.
    pub(crate) fn analyze_closures(&self) {
        for i in 0..self.body.closures.len() {
            self.analyze_closure(i);
        }
    }

    pub(crate) fn analyze_closure(&self, i: usize) {
        if self
            .r
            .borrow()
            .closures
            .get(i)
            .and_then(|x| x.as_ref())
            .is_some()
        {
            return;
        }
        let Some((sig, _, ty)) = self.closure_info.borrow().get(i).copied().flatten() else {
            return;
        };
        let c = &self.body.closures[i];
        // Locals declared inside the closure (parameters and its body's bindings).
        let mut inside: FxHashSet<LocalId> = FxHashSet::default();
        for (p, _) in &c.params {
            self.collect_bindings(*p, &mut inside);
        }
        let mut uses: FxHashMap<LocalId, Use> =
            c.owned.iter().map(|local| (*local, Use::Ref)).collect();
        self.walk_uses(c.body, &mut inside, &mut uses, Use::Value);
        let mut upvars = Vec::new();
        let mut kind = ClosureKind::Fn;
        let mut locals: Vec<(LocalId, Use)> = uses
            .into_iter()
            .filter(|(l, _)| !inside.contains(l))
            .collect();
        locals.sort_by_key(|(l, _)| l.0);
        // The coroutine of a `move` closure borrows from the closure's environment, unless
        // it moves something out of it: then the closure can only run once.
        let own_all = c.lent
            && locals.iter().any(|&(l, u)| {
                u == Use::Value
                    && !c.owned.contains(&l)
                    && !self.is_copy(self.resolve(self.r.borrow().local_tys[l.index()]))
            });
        for (l, u) in locals {
            let lty = self.resolve(self.r.borrow().local_tys[l.index()]);
            let is_copy = self.is_copy(lty);
            // Shared references are Copy, but consuming a mutable reference
            // moves it. Actual reborrows are recorded as Ref/Mut uses by the
            // coercion adjustments rather than treating every reference as Copy.
            let moved = u == Use::Value && !is_copy;
            // Copying a shared reference is as good as borrowing it, and doesn't lend.
            let copied_ref = c.lent
                && u != Use::Mut
                && matches!(self.shallow(lty).kind(), TyKind::Ref(_, Mutability::Not));
            let capture = if c.by_move || moved || own_all || copied_ref || c.owned.contains(&l) {
                CaptureKind::ByValue
            } else if u == Use::Mut {
                CaptureKind::ByRef(Mutability::Mut)
            } else {
                CaptureKind::ByRef(Mutability::Not)
            };
            if moved {
                kind = ClosureKind::FnOnce;
            } else if u == Use::Mut && kind == ClosureKind::Fn {
                kind = ClosureKind::FnMut;
            }
            upvars.push(Upvar {
                local: l,
                kind: capture,
                ty: lty,
            });
        }
        let upvar_tys: Vec<Ty> = upvars
            .iter()
            .map(|u| match u.kind {
                CaptureKind::ByValue => u.ty,
                CaptureKind::ByRef(m) => Ty::reference(u.ty, m),
            })
            .collect();
        if let TyKind::Closure(_, args) | TyKind::Coroutine(_, args) = *ty.kind() {
            let s = args.as_slice();
            let n = s.len();
            // A lending coroutine's kind isn't needed; its place holds the captures of the
            // by-move version (see `ClosureRef::by_move`).
            let lends = c.lent
                && upvars
                    .iter()
                    .any(|u| matches!(u.kind, CaptureKind::ByRef(_)));
            let kind_ty = if lends {
                Ty::tuple(&upvars.iter().map(|u| u.ty).collect::<Vec<_>>())
            } else {
                closure_kind_ty(kind)
            };
            let _ = self.infcx.unify(s[n - 3].expect_ty(), kind_ty);
            let _ = self
                .infcx
                .unify(s[n - 1].expect_ty(), Ty::tuple(&upvar_tys));
        }
        self.closure_info.borrow_mut()[i] = Some((sig, Some(kind), ty));
        self.r.borrow_mut().closures[i] = Some(ClosureResult {
            kind,
            sig,
            upvars,
            ty,
        });
    }

    fn is_copy(&self, t: Ty) -> bool {
        let Some(copy) = self.tcx.lang_item("copy") else {
            return t.is_scalar() || matches!(t.kind(), TyKind::Ref(_, Mutability::Not));
        };
        self.evaluate(Predicate::Trait(TraitRef::new(copy, Args::from_tys(&[t])))) == Eval::Holds
    }

    fn collect_bindings(&self, p: hir::PatId, out: &mut FxHashSet<LocalId>) {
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

    /// Matching only inspects a scrutinee unless a binding moves or mutably
    /// borrows part of it. Use the checked binding modes so match ergonomics
    /// and explicit `ref` bindings preserve borrowing captures.
    fn pattern_use(&self, p: hir::PatId) -> Use {
        match &self.body.pat(p).kind {
            hir::PatKind::Binding { mode, local, sub } => {
                let mode = self
                    .r
                    .borrow()
                    .binding_modes
                    .get(&p)
                    .copied()
                    .unwrap_or(*mode);
                let use_ = match mode {
                    hir::BindingMode::Ref { mutable: true } => Use::Mut,
                    hir::BindingMode::Ref { mutable: false } => Use::Ref,
                    hir::BindingMode::Value { .. } => {
                        let ty = self.resolve(self.r.borrow().local_tys[local.index()]);
                        if self.is_copy(ty) {
                            Use::Ref
                        } else {
                            Use::Value
                        }
                    }
                };
                sub.map_or(use_, |sub| use_.max(self.pattern_use(sub)))
            }
            hir::PatKind::Struct { fields, .. } => fields
                .iter()
                .map(|field| self.pattern_use(field.pat))
                .max()
                .unwrap_or(Use::Ref),
            hir::PatKind::TupleStruct { pats, .. }
            | hir::PatKind::Tuple { pats, .. }
            | hir::PatKind::Or(pats) => pats
                .iter()
                .map(|&pat| self.pattern_use(pat))
                .max()
                .unwrap_or(Use::Ref),
            hir::PatKind::Box(pat) | hir::PatKind::Deref(pat) | hir::PatKind::Ref(pat, _) => {
                self.pattern_use(*pat)
            }
            hir::PatKind::Slice {
                before,
                rest,
                after,
                ..
            } => before
                .iter()
                .chain(rest.iter())
                .chain(after)
                .map(|&pat| self.pattern_use(pat))
                .max()
                .unwrap_or(Use::Ref),
            _ => Use::Ref,
        }
    }

    /// Records how locals are used in an expression: moved, mutated or read.
    fn walk_uses(
        &self,
        e: ExprId,
        inside: &mut FxHashSet<LocalId>,
        uses: &mut FxHashMap<LocalId, Use>,
        ctx: Use,
    ) {
        let note = |l: LocalId, u: Use, uses: &mut FxHashMap<LocalId, Use>| {
            let entry = uses.entry(l).or_insert(u);
            *entry = (*entry).max(u);
        };
        let (borrow, dereferenced) = {
            let results = self.r.borrow();
            let adjustments = results
                .adjustments
                .get(&e)
                .map(Vec::as_slice)
                .unwrap_or_default();
            let borrow = adjustments
                .iter()
                .find_map(|adjustment| match adjustment.kind {
                    Adjust::Borrow(mutability) => Some(mutability),
                    _ => None,
                });
            let dereferenced = adjustments.iter().rev().find_map(|adjustment| {
                matches!(adjustment.kind, Adjust::Deref(_)).then_some(adjustment.target)
            });
            (borrow, dereferenced)
        };
        let ctx = match borrow {
            Some(Mutability::Mut) => Use::Mut,
            Some(Mutability::Not) => Use::Ref,
            // A by-value method can copy its receiver after autoderef.
            // Copying the pointee only reads the captured reference.
            None if ctx == Use::Value
                && dereferenced.is_some_and(|ty| self.is_copy(self.resolve(ty))) =>
            {
                Use::Ref
            }
            None => ctx,
        };
        let expr = self.body.expr(e);
        let walk =
            |x: ExprId,
             c: Use,
             inside: &mut FxHashSet<LocalId>,
             uses: &mut FxHashMap<LocalId, Use>| self.walk_uses(x, inside, uses, c);
        match &expr.kind {
            ExprKind::Path(hir::QPath::Resolved(None, p)) => {
                if let Res::Local(l) = p.res {
                    note(LocalId(l), ctx, uses);
                }
            }
            ExprKind::AddrOf(_, m, x) => walk(
                *x,
                if *m == Mutability::Mut {
                    Use::Mut
                } else {
                    Use::Ref
                },
                inside,
                uses,
            ),
            ExprKind::Assign(l, r) => {
                walk(*l, Use::Mut, inside, uses);
                walk(*r, Use::Value, inside, uses);
            }
            ExprKind::AssignOp(_, l, r) => {
                walk(*l, Use::Mut, inside, uses);
                walk(*r, Use::Value, inside, uses);
            }
            ExprKind::InlineAsm(asm) => {
                match asm.arm_instruction {
                    Some(hir::ArmInlineAsm::ReadDit(output)) => {
                        walk(output, Use::Mut, inside, uses)
                    }
                    Some(hir::ArmInlineAsm::WriteDit(input)) => {
                        walk(input, Use::Value, inside, uses)
                    }
                    Some(hir::ArmInlineAsm::Neon {
                        output,
                        left,
                        right,
                        ..
                    }) => {
                        walk(output, Use::Mut, inside, uses);
                        walk(left, Use::Value, inside, uses);
                        if let Some(right) = right {
                            walk(right, Use::Value, inside, uses);
                        }
                    }
                    _ => {}
                }
                for barrier in &asm.register_barriers {
                    walk(
                        barrier.operand,
                        if barrier.input_only {
                            Use::Value
                        } else {
                            Use::Mut
                        },
                        inside,
                        uses,
                    );
                }
            }
            ExprKind::Call(callee, args) => {
                // Direct closure calls borrow their environment unless they
                // consume it through FnOnce. MIR supplies that environment
                // borrow separately from ordinary expression adjustments.
                let callee_ty = {
                    let results = self.r.borrow();
                    results
                        .adjustments
                        .get(callee)
                        .and_then(|a| a.last().map(|a| a.target))
                        .unwrap_or(results.expr_tys[callee.index()])
                };
                let use_ = match *self.shallow(callee_ty).kind() {
                    TyKind::Closure(c, a) if self.call_by_move(c, a).is_some() => Use::Value,
                    TyKind::Closure(c, a) => match self.closure_kind(c, a) {
                        Some(ClosureKind::Fn) => Use::Ref,
                        Some(ClosureKind::FnMut) => Use::Mut,
                        _ => Use::Value,
                    },
                    _ => Use::Value,
                };
                walk(*callee, use_, inside, uses);
                for &arg in args {
                    walk(arg, Use::Value, inside, uses);
                }
            }
            ExprKind::Field(x, _) => {
                let xt = self
                    .r
                    .borrow()
                    .expr_tys
                    .get(x.index())
                    .copied()
                    .unwrap_or(Ty::ERROR);
                let is_ref = matches!(self.shallow(xt).kind(), TyKind::Ref(..));
                let fty = self
                    .r
                    .borrow()
                    .expr_tys
                    .get(e.index())
                    .copied()
                    .unwrap_or(Ty::ERROR);
                let u = if is_ref || self.is_copy(fty) {
                    if ctx == Use::Mut { Use::Mut } else { Use::Ref }
                } else {
                    ctx
                };
                walk(*x, u, inside, uses);
            }
            ExprKind::Binary(op, l, r) => {
                let u = if op.is_comparison() { Use::Ref } else { ctx };
                walk(*l, u, inside, uses);
                walk(*r, u, inside, uses);
            }
            ExprKind::Index(x, i) => {
                walk(
                    *x,
                    if ctx == Use::Mut { Use::Mut } else { Use::Ref },
                    inside,
                    uses,
                );
                walk(*i, Use::Value, inside, uses);
            }
            ExprKind::Unary(urc_hir::UnOp::Deref, x) => {
                let (owner, pointee) = {
                    let results = self.r.borrow();
                    (results.expr_tys[x.index()], results.expr_tys[e.index()])
                };
                // Moving out of Box consumes its contents. Capturing only a
                // reference leaves the original box owning those moved bytes.
                // Reads of Copy pointees and dereferences of borrowed owners
                // still borrow the environment rather than consume it.
                let use_ = if ctx == Use::Value
                    && matches!(*self.shallow(owner).kind(), TyKind::Adt(def, _) if self.tcx.adt_def(def).is_box)
                    && !self.is_copy(self.resolve(pointee))
                {
                    Use::Value
                } else if ctx == Use::Mut {
                    Use::Mut
                } else {
                    Use::Ref
                };
                walk(*x, use_, inside, uses);
            }
            ExprKind::MethodCall { receiver, args, .. } => {
                let callee = self
                    .r
                    .borrow()
                    .type_dependent
                    .get(&e)
                    .copied()
                    .or_else(|| self.r.borrow().overloaded.get(&e).copied());
                let rcvr_use = if let Some(callee) = callee {
                    let sig = self.tcx.fn_sig(callee.def);
                    if let Some(&first) = sig.inputs().first() {
                        match *first.kind() {
                            TyKind::Ref(_, Mutability::Mut) => Use::Mut,
                            TyKind::Ref(_, Mutability::Not) => Use::Ref,
                            _ => Use::Value,
                        }
                    } else {
                        Use::Value
                    }
                } else {
                    Use::Value
                };
                walk(*receiver, rcvr_use, inside, uses);
                for &a in args {
                    walk(a, Use::Value, inside, uses);
                }
            }
            ExprKind::Let { pat, init } => {
                self.collect_bindings(*pat, inside);
                walk(*init, self.pattern_use(*pat), inside, uses);
            }
            ExprKind::Match {
                scrutinee, arms, ..
            } => {
                let use_ = arms
                    .iter()
                    .map(|arm| self.pattern_use(arm.pat))
                    .max()
                    .unwrap_or(Use::Ref);
                walk(*scrutinee, use_, inside, uses);
                for a in arms {
                    self.collect_bindings(a.pat, inside);
                    if let Some(g) = a.guard {
                        walk(g, Use::Value, inside, uses);
                    }
                    walk(a.body, Use::Value, inside, uses);
                }
            }
            ExprKind::Block(b, _) | ExprKind::Loop { body: b, .. } => {
                self.walk_block_uses(b, inside, uses)
            }
            ExprKind::Closure(id) => {
                // It uses the environment the way it captures it.
                self.analyze_closure(id.index());
                let results = self.r.borrow();
                let captured = results.closures[id.index()].iter().flat_map(|c| &c.upvars);
                for up in captured {
                    let use_ = match up.kind {
                        CaptureKind::ByValue => Use::Value,
                        CaptureKind::ByRef(Mutability::Mut) => Use::Mut,
                        CaptureKind::ByRef(Mutability::Not) => Use::Ref,
                    };
                    note(up.local, use_, uses);
                }
            }
            ExprKind::FormatArgs(f) => {
                for &a in &f.args {
                    walk(a, Use::Ref, inside, uses);
                }
            }
            _ => {
                for child in expr_children(&expr.kind) {
                    walk(child, Use::Value, inside, uses);
                }
            }
        }
        let _ = Span::DUMMY;
    }

    fn walk_block_uses(
        &self,
        b: &hir::Block,
        inside: &mut FxHashSet<LocalId>,
        uses: &mut FxHashMap<LocalId, Use>,
    ) {
        for s in &b.stmts {
            match &s.kind {
                hir::StmtKind::Let { pat, init, els, .. } => {
                    self.collect_bindings(*pat, inside);
                    if let Some(i) = init {
                        self.walk_uses(*i, inside, uses, self.pattern_use(*pat));
                    }
                    if let Some(e) = els {
                        self.walk_block_uses(e, inside, uses);
                    }
                }
                hir::StmtKind::Expr(e) => self.walk_uses(*e, inside, uses, Use::Value),
            }
        }
        if let Some(t) = b.tail {
            self.walk_uses(t, inside, uses, Use::Value);
        }
    }
}

/// How a closure uses a captured local, weakest first.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Use {
    Ref,
    Mut,
    Value,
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
        ExprKind::InlineAsm(asm) => asm
            .register_barriers
            .iter()
            .map(|b| b.operand)
            .chain(
                match asm.arm_instruction {
                    Some(
                        hir::ArmInlineAsm::ReadDit(operand) | hir::ArmInlineAsm::WriteDit(operand),
                    ) => [Some(operand), None, None],
                    Some(hir::ArmInlineAsm::Neon {
                        output,
                        left,
                        right,
                        ..
                    }) => [Some(output), Some(left), right],
                    _ => [None; 3],
                }
                .into_iter()
                .flatten(),
            )
            .collect(),
        ExprKind::Call(f, args) => std::iter::once(*f).chain(args.iter().copied()).collect(),
        ExprKind::MethodCall { receiver, args, .. } => std::iter::once(*receiver)
            .chain(args.iter().copied())
            .collect(),
        ExprKind::Binary(_, a, b)
        | ExprKind::Assign(a, b)
        | ExprKind::AssignOp(_, a, b)
        | ExprKind::Index(a, b) => vec![*a, *b],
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
