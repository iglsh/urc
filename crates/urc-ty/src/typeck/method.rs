//! Autoderef and method calls.

use super::{Adjust, Adjustment, Callee, Expectation, FnCtxt, OverloadedDeref};
use crate::collect::{SimplifiedType, simplify};
use crate::lower_ty::TyLowerer;
use crate::traits::Eval;
use crate::ty::*;
use urc_hir as hir;
use urc_hir::{DefId, DefKind, ExprId, Mutability};
use urc_span::{Diag, Edition, Span, Symbol, sym};

pub(super) struct TraitMethodCandidate {
    method: DefId,
    container: DefId,
    requires_bound: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum MethodMatch {
    /// By a bound in scope; `parameter`: about a type parameter, whose bounds need no import.
    Bound {
        parameter: bool,
    },
    Other,
}

/// One autoderef step: the type, and how it was reached (`None` for the start).
pub(crate) type Step = (Ty, Option<Option<OverloadedDeref>>);

/// A chosen method: which, from where, and how the receiver gets there.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Pick {
    pub method: DefId,
    pub container: DefId,
    pub step: usize,
    pub autoref: Option<Mutability>,
    /// The receiver is an array used as a slice.
    pub unsize: bool,
    /// A `*mut T` receiver of a method on `*const T`.
    pub const_ptr: bool,
}

impl<'a, 'h> FnCtxt<'a, 'h> {
    /// The types reachable from `ty` by dereferencing: references and `Box` (built-in),
    /// then `Deref` impls. Raw pointers are not dereferenced implicitly.
    pub(crate) fn autoderef_steps(&self, ty: Ty, span: Span) -> Vec<Step> {
        self.autoderef_steps_with(ty, span, true)
    }

    /// [`Self::autoderef_steps`]; without `guess` it stops where the only `Deref` impl there is
    /// would say what a type still unknown is (`Foo<_>` with an impl for `Foo<()>`).
    fn autoderef_steps_with(&self, ty: Ty, span: Span, guess: bool) -> Vec<Step> {
        let mut steps: Vec<Step> = vec![(ty, None)];
        let mut cur = ty;
        for step in 0.. {
            if step == self.tcx.hir.recursion_limit.max(128) {
                let message = "reached the recursion limit while auto-dereferencing";
                let message = format!("{message} `{}`", self.resolve(cur));
                if !self.derefs_forever.replace(true) {
                    self.emit(Diag::error(message).code("E0055").span(span, ""));
                }
                break;
            }
            let c = self.structurally_resolve(cur);
            if c.is_ty_var() || c.is_error() {
                break;
            }
            match *c.kind() {
                TyKind::Ref(t, _) => {
                    steps.push((t, Some(None)));
                    cur = t;
                    continue;
                }
                TyKind::Adt(d, args) if self.tcx.adt_def(d).is_box => {
                    let t = args.ty(0);
                    steps.push((t, Some(None)));
                    cur = t;
                    continue;
                }
                _ => {}
            }
            let Some(deref) = self.tcx.lang_item("deref") else {
                break;
            };
            let tr = TraitRef::new(deref, Args::from_tys(&[c]));
            if self.evaluate(Predicate::Trait(tr)) == Eval::Fails {
                break;
            }
            let Some(target) = self
                .tcx
                .lang_item("deref_target")
                .or_else(|| self.tcx.assoc_item(deref, sym::Target, false))
            else {
                break;
            };
            let Some(method) = self.tcx.assoc_item(deref, sym::deref, true) else {
                break;
            };
            let target = Ty::new(TyKind::Alias(
                AliasKind::Projection,
                AliasTy {
                    def: target,
                    args: tr.args,
                    index: 0,
                },
            ));
            let t = if guess || !self.resolve(c).has_infer() {
                self.normalize(target)
            } else {
                let known = self.resolve(c);
                let pending = self.obligations.borrow().len();
                let t = self.infcx.commit_if_ok(|| {
                    let t = self.normalize(target);
                    if self.resolve(c) == known {
                        Ok(t)
                    } else {
                        Err(())
                    }
                });
                let Ok(t) = t else {
                    self.obligations.borrow_mut().truncate(pending);
                    break;
                };
                t
            };
            steps.push((
                t,
                Some(Some(OverloadedDeref {
                    method,
                    args: tr.args,
                    mutbl: Mutability::Not,
                })),
            ));
            cur = t;
        }
        steps
    }

    pub(crate) fn autoderef_adjustments(&self, steps: &[Step]) -> Vec<Adjustment> {
        steps
            .iter()
            .skip(1)
            .map(|(t, how)| Adjustment {
                kind: Adjust::Deref(how.unwrap_or(None)),
                target: *t,
            })
            .collect()
    }

    /// Deref adjustments for `steps[1..]` starting after a first built-in deref (coercions
    /// begin from `&T`, already dereferenced once).
    pub(crate) fn autoderef_adjustments_from(
        &self,
        steps: &[Step],
        m: Mutability,
    ) -> Vec<Adjustment> {
        steps
            .iter()
            .skip(1)
            .map(|(t, how)| {
                let kind = match how.unwrap_or(None) {
                    Some(o) => Adjust::Deref(Some(OverloadedDeref { mutbl: m, ..o })),
                    None => Adjust::Deref(None),
                };
                Adjustment { kind, target: *t }
            })
            .collect()
    }

    pub(crate) fn record_autoderef(&self, e: ExprId, steps: &[Step]) {
        let adj = self.autoderef_adjustments(steps);
        self.add_adjustments(e, adj);
    }

    // ---------------------------------------------------------------------------------------
    // Method calls

    pub(crate) fn check_method_call(
        &self,
        e: ExprId,
        receiver: ExprId,
        segment: &hir::PathSegment,
        args: &[ExprId],
        expected: Expectation,
    ) -> Ty {
        let rcvr_ty = self.check_expr(receiver);
        let span = self.span(e);
        let name = segment.ident.name;
        let mut steps = self.autoderef_steps_with(rcvr_ty, span, false);
        // A method of something that is only known to come from a `!` is one of `!`.
        if let Some(&(last, _)) = steps.last()
            && self.shallow(last).is_ty_var()
        {
            self.select_where_possible();
            let last = self.shallow(last);
            if last.is_ty_var()
                && (self.diverging_vars.borrow().iter()).any(|&v| self.shallow(v) == last)
            {
                let _ = self.infcx.unify(last, Ty::NEVER);
            }
            steps = self.autoderef_steps_with(rcvr_ty, span, false);
        }
        let mut pick = self.probe_method(&steps, name, Some(args.len()), span);
        if pick.is_none() {
            self.select_where_possible();
            let rcvr_ty = self.resolve(rcvr_ty);
            steps = self.autoderef_steps(rcvr_ty, span);
            pick = self.probe_method(&steps, name, Some(args.len()), span);
        }
        let Some(pick) = pick else {
            for &a in args {
                self.check_expr(a);
            }
            let rt = self.resolve(rcvr_ty);
            if !rt.has_errors() {
                self.ignore_privacy.set(true);
                let private = self.probe_method(&steps, name, None, span);
                self.ignore_privacy.set(false);
                if let Some(private) = private.filter(|pick| !self.can_use(pick.method)) {
                    self.report_private(private.method, segment.ident.span);
                } else if rt.is_ty_var() {
                    self.emit(
                        Diag::error("type annotations needed")
                            .code("E0282")
                            .span(self.span(receiver), "type must be known at this point"),
                    );
                } else {
                    self.emit(
                        Diag::error(format!(
                            "no method named `{}` found for {} `{rt}` in the current scope",
                            segment.ident,
                            ty_descr(rt)
                        ))
                        .code("E0599")
                        .span(segment.ident.span, "method not found"),
                    );
                }
            }
            return Ty::ERROR;
        };
        self.tcx
            .check_stability(self.owner, pick.method, segment.ident.span);
        // Receiver adjustments.
        let mut adj = self.autoderef_adjustments(&steps[..=pick.step]);
        let mut self_ty = steps[pick.step].0;
        let mut receiver_mutability = pick.autoref;
        if pick.unsize {
            let elem = match *self.shallow(self_ty).kind() {
                TyKind::Array(t, _) => t,
                _ => self_ty,
            };
            let m = pick.autoref.unwrap_or(Mutability::Not);
            adj.push(Adjustment {
                kind: Adjust::Borrow(m),
                target: Ty::reference(self_ty, m),
            });
            self_ty = Ty::slice(elem);
            adj.push(Adjustment {
                kind: Adjust::Unsize,
                target: Ty::reference(self_ty, m),
            });
            if pick.autoref.is_none() {
                adj.push(Adjustment {
                    kind: Adjust::Deref(None),
                    target: self_ty,
                });
            }
        } else if pick.const_ptr
            && let TyKind::RawPtr(pointee, _) = *self.structurally_resolve(self_ty).kind()
        {
            adj.push(Adjustment {
                kind: Adjust::MutToConstPointer,
                target: Ty::ptr(pointee, Mutability::Not),
            });
        } else if let Some(m) = pick.autoref {
            adj.push(Adjustment {
                kind: Adjust::Borrow(m),
                target: Ty::reference(self_ty, m),
            });
        } else if let TyKind::Ref(inner, m) = *self.structurally_resolve(self_ty).kind() {
            // A receiver that is a reference is reborrowed, also when `self` is by value: it
            // isn't moved out of where it is, and a closure captures what it points to.
            if m == Mutability::Mut {
                receiver_mutability = Some(m);
            }
            adj.push(Adjustment {
                kind: Adjust::Deref(None),
                target: inner,
            });
            adj.push(Adjustment {
                kind: Adjust::Borrow(m),
                target: Ty::reference(inner, m),
            });
        }
        let adjusted = adj.last().map_or(self_ty, |a| a.target);
        // Overloaded derefs of a `&mut self` receiver must be `DerefMut`.
        if matches!(receiver_mutability, Some(Mutability::Mut)) {
            for a in adj.iter_mut() {
                if let Adjust::Deref(Some(o)) = &mut a.kind {
                    o.mutbl = Mutability::Mut;
                }
            }
        }
        self.add_adjustments(receiver, adj);
        let (method_args, sig) = self.instantiate_method(pick, adjusted, segment, span);
        if let Some(&first) = sig.inputs().first() {
            if self.infcx.unify(first, adjusted).is_err()
                && self.infcx.unify(first, self.normalize(adjusted)).is_err()
            {
                self.report_mismatch(
                    self.span(receiver),
                    first,
                    adjusted,
                    crate::infer::TypeError::Mismatch(first, adjusted),
                );
            }
        }
        if sig.unsafe_ {
            self.require_unsafe_call(pick.method, span);
        }
        self.r.borrow_mut().type_dependent.insert(
            e,
            Callee {
                def: pick.method,
                args: method_args,
            },
        );
        // The method's where-clauses (and its container's).
        for p in self.tcx.predicates_of(pick.method).iter() {
            self.register(p.subst(method_args), span);
        }
        if self.tcx.is_trait(pick.container) {
            let g = self.tcx.generics_of(pick.container);
            let trait_args = method_args.truncate(g.count() as usize);
            self.register(
                Predicate::Trait(TraitRef::new(pick.container, trait_args)),
                span,
            );
            for p in self.tcx.predicates_of(pick.container).iter() {
                self.register(p.subst(trait_args), span);
            }
        } else {
            let g = self.tcx.generics_of(pick.container);
            let impl_args = method_args.truncate(g.count() as usize);
            for p in self.tcx.predicates_of(pick.container).iter() {
                self.register(p.subst(impl_args), span);
            }
        }
        let rest = &sig.inputs()[1.min(sig.inputs().len())..];
        let expected_inputs = self.expected_inputs_for(rest, sig.output(), expected);
        self.check_args_with(span, rest, &expected_inputs, args, sig.c_variadic);
        let out = sig.output();
        if let Some(h) = expected.only_has_type() {
            let _ = self.infcx.probe(|| self.infcx.unify(h, out).is_ok());
        }
        out
    }

    /// Generic arguments and signature of a picked method: the container's arguments
    /// (fresh, the impl's tied to the receiver type), then the method's own (explicit or
    /// fresh).
    fn instantiate_method(
        &self,
        pick: Pick,
        adjusted: Ty,
        segment: &hir::PathSegment,
        span: Span,
    ) -> (Args, FnSig) {
        let solver = self.solver();
        let container_args = solver.fresh_args(pick.container);
        let infer = |s: Span| self.next_ty_var(s);
        let infer_const = |ty: Ty| self.infcx.new_const_var(ty);
        let lowerer = TyLowerer::with_infer(self.tcx, self.owner, &infer, &infer_const);
        let args = lowerer.lower_args(
            pick.method,
            segment.args.as_deref(),
            container_args.as_slice(),
            None,
            span,
        );
        let raw_sig = self.tcx.fn_sig(pick.method).subst(args);
        // Tie the container's variables to the known receiver before
        // normalizing its projections and registering their obligations.
        // Otherwise e.g. Vec<T>::spec_extend normalizes with an unknown T.
        if let Some(&receiver) = raw_sig.inputs().first() {
            let _ = self.infcx.unify(receiver, adjusted);
        }
        // An object can have a trait twice, `Super<u8> + Super<u16>`: the first is meant.
        if let Some(this) = container_args.get(0).and_then(|arg| arg.as_ty())
            && let this = self.shallow(this)
            && let TyKind::Dynamic(preds) = *this.kind()
            && self.tcx.is_trait(pick.container)
            && self.infcx.resolve_args(container_args).has_infer()
            && let Some(tr) =
                (solver.object_traits(this, preds).into_iter()).find(|tr| tr.def == pick.container)
        {
            let _ = self.infcx.unify_args(container_args, tr.args);
        }
        let sig = self.normalize_sig(raw_sig);
        (args, sig)
    }

    /// Finds the method `name` for a receiver: at each autoderef step, by value, then `&`,
    /// then `&mut`; inherent methods before trait methods. Arrays also try as slices.
    pub(crate) fn probe_method(
        &self,
        steps: &[Step],
        name: Symbol,
        arg_count: Option<usize>,
        span: Span,
    ) -> Option<Pick> {
        let mut all_steps: Vec<(Ty, bool)> = steps.iter().map(|(t, _)| (*t, false)).collect();
        if let Some(&(last, _)) = steps.last()
            && let TyKind::Array(elem, _) = *self.shallow(last).kind()
        {
            all_steps.push((Ty::slice(elem), true));
        }
        let last_real = steps.len() - 1;
        // Receiver candidates are ordered before method origin: a trait
        // method on &T wins over an inherent method reached by dereferencing
        // to T. Inherent methods win only for the same receiver candidate.
        for (i, &(step_ty, unsize)) in all_steps.iter().enumerate() {
            let step_ty = self.structurally_resolve(step_ty);
            if step_ty.is_ty_var() {
                return None;
            }
            // A custom receiver can name a method on a deref target while
            // the call still passes the original pointer (or borrows it).
            let receiver_targets = if !unsize { &steps[i + 1..] } else { &[] };
            // Virtual calls split the receiver into a data pointer and
            // vtable. Only extend that ABI to validated transparent wrappers.
            let object_target = receiver_targets
                .iter()
                .map(|&(ty, _)| self.shallow(ty))
                .find(|ty| matches!(ty.kind(), TyKind::Dynamic(_)))
                .filter(|_| {
                    matches!(step_ty.kind(), TyKind::Adt(..))
                        && self
                            .tcx
                            .lang_item("coerce_pointee_validated")
                            .is_some_and(|marker| {
                                let tr = TraitRef::new(marker, Args::from_tys(&[step_ty]));
                                self.evaluate(Predicate::Trait(tr)) == Eval::Holds
                            })
                });
            // As in rustc, the methods of `*const T` come last for a `*mut T`.
            let const_ptr = match *step_ty.kind() {
                TyKind::RawPtr(pointee, Mutability::Mut) => Some(Ty::ptr(pointee, Mutability::Not)),
                _ => None,
            };
            let receivers = [None, Some(Mutability::Not), Some(Mutability::Mut)]
                .map(|autoref| (step_ty, autoref, false))
                .into_iter()
                .chain(const_ptr.map(|ty| (ty, None, true)));
            for (step_ty, autoref, const_ptr) in receivers {
                let adjusted = match autoref {
                    None => step_ty,
                    Some(m) => Ty::reference(step_ty, m),
                };
                let inherent =
                    self.probe_inherent(step_ty, adjusted, receiver_targets, name, arg_count, span);
                let object_target = if autoref.is_none() {
                    object_target
                } else {
                    None
                };
                let pick = match inherent {
                    Some((method, _)) if self.is_unstable(method) => {
                        // An unstable library extension must not shadow an
                        // available trait method in a dependent crate.
                        self.probe_traits(step_ty, adjusted, object_target, name, arg_count, span)
                            .or(inherent)
                    }
                    Some(_) => inherent,
                    None => {
                        self.probe_traits(step_ty, adjusted, object_target, name, arg_count, span)
                    }
                };
                if let Some((method, container)) = pick {
                    return Some(Pick {
                        method,
                        container,
                        step: if unsize { last_real } else { i },
                        autoref,
                        unsize,
                        const_ptr,
                    });
                }
            }
        }
        None
    }

    /// The method's receiver parameter type, instantiated with fresh variables, unified with
    /// the adjusted receiver: does the candidate apply?
    fn method_match(
        &self,
        method: DefId,
        container: DefId,
        step_ty: Ty,
        adjusted: Ty,
        arg_count: Option<usize>,
        object_receiver: Option<Ty>,
    ) -> Option<MethodMatch> {
        let Some(item) = self.tcx.hir.get_item(method) else {
            return None;
        };
        let hir::ItemKind::Fn(f) = &item.kind else {
            return None;
        };
        if !f.sig.has_self {
            return None;
        }
        let declared = self.tcx.fn_sig(method);
        if let Some(expected_args) = arg_count
            && !declared.c_variadic
            && declared.inputs().len().saturating_sub(1) != expected_args
        {
            return None;
        }
        // A borrowed receiver cannot match a known non-reference or a different
        // mutability. Avoid creating speculative variables for these common misses.
        if let Some(first) = declared.inputs().first()
            && let TyKind::Ref(_, required) = *first.kind()
        {
            match *adjusted.kind() {
                TyKind::Ref(_, actual) if actual != required => return None,
                TyKind::Ref(..) | TyKind::Infer(_) | TyKind::Alias(..) => {}
                _ => return None,
            }
        }
        self.infcx.probe(|| {
            let solver = self.solver();
            // The method's `Self` (a trait's, or an impl's arguments) is whatever makes its
            // receiver type the adjusted receiver: `&self` at a `&T` step means `Self = T`,
            // `self: Pin<&mut Self>` at `Pin<&mut Pin<P>>` means `Self = Pin<P>` (rustc).
            let _ = step_ty;
            let args = solver.fresh_args(method);
            let container_args = args.truncate(self.tcx.generics_of(container).count() as usize);
            let sig = declared.subst(args);
            let Some(&first) = sig.inputs().first() else {
                return None;
            };
            // Normalized here, not through the body's obligations: this is only a probe.
            let mut pending = Vec::new();
            let first = solver.normalize(self.resolve(first), &mut pending);
            // An `impl Trait` of this function has the methods of its bounds, not of what it hides.
            let unified = (self.infcx).with_opaque_types(|| self.infcx.unify(first, adjusted));
            if unified.is_err() {
                return None;
            }
            if pending.iter().any(|p| self.evaluate(*p) == Eval::Fails) {
                return None;
            }
            if self.tcx.is_trait(container) {
                let g = self.tcx.generics_of(container);
                let trait_args = args.truncate(g.count() as usize);
                let tr = TraitRef::new(container, trait_args);
                // An out-of-scope method borrowed from an object must use
                // the object as Self, even while probing an owning pointer.
                if let Some(object) = object_receiver
                    && self.infcx.unify(tr.self_ty(), object).is_err()
                {
                    return None;
                }
                let r = self.evaluate(Predicate::Trait(tr));
                // `URC_DEBUG_METHOD=<name>`: why a trait's method does or doesn't apply.
                if std::env::var("URC_DEBUG_METHOD")
                    .is_ok_and(|n| n == self.tcx.hir.name(method).as_str())
                {
                    eprintln!(
                        "method `{}` of `{}` at step `{}` (receiver `{}`): `{}: {}` {:?}",
                        self.tcx.hir.name(method),
                        self.tcx.def_path(container),
                        self.resolve(step_ty),
                        self.resolve(adjusted),
                        self.resolve(tr.self_ty()),
                        self.tcx.def_path(container),
                        r
                    );
                }
                if r == Eval::Fails {
                    return None;
                }
                let receiver = self.resolve(tr.self_ty());
                let matches_bound = self.env.preds.iter().any(|predicate| {
                    let Predicate::Trait(bound) = predicate else {
                        return false;
                    };
                    bound.def == container
                        && self.resolve(bound.self_ty()) == receiver
                        && self
                            .infcx
                            .probe(|| self.infcx.unify_args(bound.args, tr.args).is_ok())
                });
                return Some(if matches_bound {
                    MethodMatch::Bound {
                        parameter: matches!(receiver.kind(), TyKind::Param(..)),
                    }
                } else {
                    MethodMatch::Other
                });
            }
            // Inherent impl: its where-clauses must be satisfiable, and so must whatever the
            // return type projects from (rustc normalizes it while probing).
            let mut projections = Projections(Vec::new());
            if sig.output().has_aliases() {
                crate::fold::TypeFolder::fold_ty(&mut projections, sig.output());
            }
            let projects = projections.0.iter().all(|alias| {
                self.tcx.assoc_container(alias.def).is_none_or(|trait_| {
                    let n = self.tcx.generics_of(trait_).count() as usize;
                    let tr = TraitRef::new(trait_, alias.args.truncate(n));
                    !self.tcx.is_trait(trait_) || self.evaluate(Predicate::Trait(tr)) != Eval::Fails
                })
            });
            if !projects {
                return None;
            }
            let mut open = Vec::new();
            for p in self.tcx.predicates_of(container).iter() {
                let p = p.subst(container_args);
                match self.evaluate(p) {
                    Eval::Fails => return None,
                    Eval::Holds if !matches!(p, Predicate::Projection(..)) => {}
                    _ => open.push(p),
                }
            }
            // What one clause infers can refute another (`A: Tr<Out = B>, B: Other`).
            if open.len() > 1 {
                solver.solve_now(open.clone());
                if open.iter().any(|&p| self.evaluate(p) == Eval::Fails) {
                    return None;
                }
            }
            Some(MethodMatch::Other)
        })
    }

    fn probe_inherent(
        &self,
        step_ty: Ty,
        adjusted: Ty,
        receiver_targets: &[Step],
        name: Symbol,
        arg_count: Option<usize>,
        span: Span,
    ) -> Option<(DefId, DefId)> {
        let mut simps = Vec::new();
        if let Some(st) = simplify(step_ty) {
            simps.push(st);
        }
        // At a by-value &T candidate, inherent methods declared on T with
        // receiver &self are already candidates. Do not defer them until
        // after trait methods on that same &T receiver.
        let mut receiver = adjusted;
        // An arbitrary receiver such as `&mut &[T]` belongs to the
        // slice impl before any references are dereferenced at the call site.
        for _ in 0..16 {
            let TyKind::Ref(pointee, _) = *receiver.kind() else {
                break;
            };
            receiver = self.structurally_resolve(pointee);
            if let Some(st) = simplify(receiver)
                && !simps.contains(&st)
            {
                simps.push(st);
            }
        }
        if let Some(pin) = self.tcx.lang_item("pin")
            && let TyKind::Adt(d, args) = *step_ty.kind()
            && d == pin
            && let Some(p) = args.get(0).and_then(|a| a.as_ty())
        {
            let target = match *p.kind() {
                TyKind::Ref(t, _) | TyKind::RawPtr(t, _) => t,
                _ => p,
            };
            if let Some(st) = simplify(target) {
                simps.push(st);
            }
        }
        if let Some(boxed) = self.tcx.lang_item("owned_box")
            && let TyKind::Adt(d, args) = *step_ty.kind()
            && d == boxed
            && let Some(p) = args.get(0).and_then(|a| a.as_ty())
        {
            if let Some(st) = simplify(p) {
                simps.push(st);
            }
        }
        let mut custom_targets = false;
        for &(target, _) in receiver_targets {
            if let Some(key @ (SimplifiedType::Adt(_) | SimplifiedType::Dyn(Some(_)))) =
                simplify(self.structurally_resolve(target))
                && !simps.contains(&key)
            {
                simps.push(key);
                custom_targets = true;
            }
        }
        let mut found = None;
        for st in simps {
            for imp in self.tcx.inherent_impls(st, name) {
                if let Some(m) = self.tcx.assoc_item(imp, name, true)
                    && self.tcx.hir.def_kind(m) == DefKind::AssocFn
                    && self.can_use(m)
                    && self
                        .method_match(m, imp, step_ty, adjusted, arg_count, None)
                        .is_some()
                {
                    if let Some((previous, _)) = found {
                        if custom_targets && previous != m {
                            self.emit(
                                Diag::error(format!(
                                    "multiple applicable items in scope: `{name}`"
                                ))
                                .code("E0034")
                                .span(span, format!("multiple `{name}` found"))
                                .label(self.tcx.hir.item(previous).span, "first candidate")
                                .label(self.tcx.hir.item(m).span, "second candidate"),
                            );
                            return found;
                        }
                        break;
                    }
                    found = Some((m, imp));
                }
            }
        }
        found
    }

    /// Whether using another crate's item takes a feature this crate didn't enable.
    pub(super) fn is_unstable(&self, item: DefId) -> bool {
        self.tcx.hir.missing_feature(self.owner, item).is_some()
    }

    fn probe_traits(
        &self,
        step_ty: Ty,
        adjusted: Ty,
        object_target: Option<Ty>,
        name: Symbol,
        arg_count: Option<usize>,
        span: Span,
    ) -> Option<(DefId, DefId)> {
        let candidates = self.trait_method_candidates(name);
        let mut extra_traits = Vec::new();
        // `dyn Trait`: its traits' methods are callable without importing them.
        // Include the object inside Box at the by-value step: a receiver of
        // `self: Box<Self>` consumes the box rather than its dereferenced value.
        let object_ty = match *self.shallow(step_ty).kind() {
            TyKind::Adt(def, args) if self.tcx.adt_def(def).is_box => args.ty(0),
            _ => object_target.unwrap_or(step_ty),
        };
        if let TyKind::Dynamic(preds) = *object_ty.kind() {
            for t in self.solver().object_traits(object_ty, preds) {
                if !extra_traits.contains(&t.def) {
                    extra_traits.push(t.def);
                }
            }
        }
        let mut found = Vec::new();
        let object_receiver = matches!(object_ty.kind(), TyKind::Dynamic(_)).then_some(object_ty);
        let extra_methods = extra_traits.into_iter().filter_map(|trait_def| {
            let method = self.find_trait_method(trait_def, name)?;
            Some((
                method,
                self.tcx.assoc_container(method).unwrap_or(trait_def),
                object_receiver,
                false,
            ))
        });
        let scoped = candidates.iter().map(|candidate| {
            (
                candidate.method,
                candidate.container,
                None,
                candidate.requires_bound,
            )
        });
        // `into_iter` on an array or boxed slice borrows it in the editions from before they
        // were iterable by value.
        let edition = span.expn_edition().unwrap_or(Edition::E2024);
        let skipped = |container: DefId| {
            let old = match *adjusted.kind() {
                TyKind::Array(..) => edition < Edition::E2021,
                TyKind::Adt(def, args) if self.tcx.adt_def(def).is_box => {
                    edition < Edition::E2024
                        && matches!(self.shallow(args.ty(0)).kind(), TyKind::Slice(_))
                }
                _ => false,
            };
            old && self.tcx.hir.get_item(container).is_some_and(|item| {
                (item.attrs.rustc.iter())
                    .any(|name| name.as_str() == "rustc_skip_during_method_dispatch")
            })
        };
        for (m, container, object, requires_bound) in scoped.chain(extra_methods) {
            if skipped(container) {
                continue;
            }
            if let Some(applicability) =
                self.method_match(m, container, step_ty, adjusted, arg_count, object)
                && (!requires_bound || applicability == MethodMatch::Bound { parameter: true })
                && !found.iter().any(|(method, _, _)| *method == m)
            {
                found.push((m, container, applicability));
            }
        }
        // A bound must apply to the receiver at this step. Merely seeing its
        // trait in the environment can promote a blanket impl for another type.
        if found
            .iter()
            .any(|entry| matches!(entry.2, MethodMatch::Bound { .. }))
        {
            found.retain(|entry| matches!(entry.2, MethodMatch::Bound { .. }));
        }
        // What a library may still name so gives way to what is meant today.
        if found.len() > 1 && found.iter().any(|entry| !self.is_unstable(entry.0)) {
            found.retain(|entry| !self.is_unstable(entry.0));
        }
        let &(method, container, _) = found.first()?;
        if found.len() > 1 {
            let names: Vec<String> = found
                .iter()
                .map(|&(_, trait_def, _)| format!("`{}`", self.tcx.def_path(trait_def)))
                .collect();
            self.emit(
                Diag::error(format!(
                    "multiple applicable items in scope: `{name}` from {}",
                    names.join(" and ")
                ))
                .code("E0034")
                .span(span, format!("multiple `{name}` found")),
            );
        }
        Some((method, container))
    }

    /// Scope and environment membership are immutable; receiver applicability
    /// remains speculative and is checked separately at every autoderef step.
    fn trait_method_candidates(&self, name: Symbol) -> std::sync::Arc<[TraitMethodCandidate]> {
        let key = (self.block_scopes.borrow().last().copied(), name);
        if let Some(candidates) = self.method_candidates.borrow().get(&key) {
            return candidates.clone();
        }
        let mut lexical = self.traits_here();
        // A trait alias in scope brings the traits it names.
        let mut next = 0;
        while let Some(&def) = lexical.get(next) {
            next += 1;
            if self.tcx.hir.def_kind(def) == DefKind::TraitAlias {
                let alias_self = Ty::param(
                    self.tcx.generics_of(def).parent_count,
                    urc_span::kw::SelfUpper,
                );
                for predicate in self.tcx.predicates_of(def).iter() {
                    if let Predicate::Trait(named) = predicate
                        && named.self_ty() == alias_self
                        && !lexical.contains(&named.def)
                    {
                        lexical.push(named.def);
                    }
                }
            }
        }
        let mut traits = lexical.clone();
        for predicate in &self.env.preds {
            if let Predicate::Trait(trait_ref) = predicate
                && !traits.contains(&trait_ref.def)
            {
                traits.push(trait_ref.def);
            }
        }
        let candidates: std::sync::Arc<[TraitMethodCandidate]> = traits
            .into_iter()
            .filter_map(|trait_def| {
                let method = self.find_trait_method(trait_def, name)?;
                Some(TraitMethodCandidate {
                    method,
                    container: self.tcx.assoc_container(method).unwrap_or(trait_def),
                    requires_bound: !lexical.contains(&trait_def),
                })
            })
            .collect::<Vec<_>>()
            .into();
        self.method_candidates
            .borrow_mut()
            .insert(key, candidates.clone());
        candidates
    }

    /// A method of a trait or one of its supertraits.
    fn find_trait_method(&self, t: DefId, name: Symbol) -> Option<DefId> {
        if let Some(m) = self.tcx.assoc_item(t, name, true)
            && self.tcx.hir.def_kind(m) == DefKind::AssocFn
        {
            return Some(m);
        }
        None
    }
}

/// The projections in a type.
pub(super) struct Projections(pub Vec<AliasTy>);

impl crate::fold::TypeFolder for Projections {
    fn fold_ty(&mut self, t: Ty) -> Ty {
        if let TyKind::Alias(AliasKind::Projection, alias) = *t.kind() {
            self.0.push(alias);
        }
        if t.has_aliases() {
            crate::fold::super_fold_ty(t, self);
        }
        t
    }
}

fn ty_descr(t: Ty) -> &'static str {
    match t.kind() {
        TyKind::Adt(..) => "type",
        TyKind::Ref(..) => "reference",
        TyKind::Param(..) => "type parameter",
        _ => "type",
    }
}
