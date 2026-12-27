//! Pattern matching to MIR.
//!
//! Arms are tried in order. A pattern with or-patterns inside is expanded into its
//! alternatives (each a choice at every `|`); an alternative is tested completely before
//! bindings are exposed to its guard. Owned bindings move only after guard success.
//! A failing test or guard goes on to
//! the next alternative, then the next arm. Simple and correct; a decision tree that shares
//! tests between arms is a later optimization.

use super::Builder;
use crate::mir::*;
use urc_hir as hir;
use urc_hir::{BindingMode, Mutability, PatId, PatKind, RangeEnd};
use urc_span::{FxHashMap, Span};
use urc_ty::{Args, Ty, TyKind};

type Choices = FxHashMap<PatId, usize>;
type GuardAliases = Option<Vec<(hir::LocalId, Option<Place>)>>;

impl<'a, 'h> Builder<'a, 'h> {
    pub(crate) fn match_into(
        &mut self,
        dest: Place,
        block: BasicBlock,
        scrutinee: hir::ExprId,
        arms: &[hir::Arm],
        span: Span,
    ) -> BasicBlock {
        let pats: Vec<PatId> = arms.iter().map(|arm| arm.pat).collect();
        let (b, place) = self.matched_place(block, scrutinee, &pats);
        let join = self.new_block();
        let mut next = b;
        for arm in arms {
            let outer = self.enter_scope(true);
            let arm_scope = self.scopes.len() - 1;
            // What a guard creates lives until the end of the arm, but goes before the
            // pattern's variables.
            let guard_outer = self.enter_scope(true);
            let guard_scope = self.scopes.len() - 1;
            let body_block = self.new_block();
            // Declared in the order they first appear, whichever alternative matches.
            self.variables = arm_scope;
            self.declare_bindings(arm.pat);
            self.variables = guard_scope;
            for choices in self.alternatives(arm.pat, arm.guard.is_some()) {
                let fail = self.new_block();
                let ok = self.test_pattern(next, arm.pat, place.clone(), fail, &choices);
                let ok = if let Some(guard) = arm.guard {
                    let mut aliases = Some(Vec::new());
                    let guarded =
                        self.bind_pattern_inner(ok, arm.pat, place.clone(), &choices, &mut aliases);
                    let passed = self.new_block();
                    let failed = self.new_block();
                    self.test_cond(guarded, guard, passed, failed);
                    self.end_scopes(failed, guard_scope, arm.span);
                    self.goto(failed, fail, arm.span);
                    for (local, previous) in aliases.unwrap().into_iter().rev() {
                        match previous {
                            Some(place) => {
                                self.var_map.insert(local, place);
                            }
                            None => {
                                self.var_map.remove(&local);
                            }
                        }
                    }
                    passed
                } else {
                    ok
                };
                let ok = self.bind_pattern(ok, arm.pat, place.clone(), &choices);
                self.goto(ok, body_block, arm.span);
                next = fail;
            }
            let end = self.expr_into(dest.clone(), body_block, arm.body);
            self.leave_scope(end, guard_outer, arm.span);
            self.leave_scope(end, outer, arm.span);
            self.goto(end, join, arm.span);
        }
        self.terminate(next, TerminatorKind::Unreachable, span);
        join
    }

    /// The place `pats` are matched against. A `ref mut` in one of them borrows from it
    /// mutably, which overloaded dereferences on the way need to know.
    pub(super) fn matched_place(
        &mut self,
        mut block: BasicBlock,
        scrutinee: hir::ExprId,
        pats: &[PatId],
    ) -> (BasicBlock, Place) {
        let mutable = pats
            .iter()
            .any(|&pat| self.tr.pat_has_ref_mut(self.hir, pat));
        // `let ref x = 1;` borrows from a promoted constant.
        if !mutable && self.promotable_matched(scrutinee, pats) {
            if self.overflow_checks && self.may_overflow(scrutinee) {
                let value = self.temp(self.expr_ty(scrutinee), self.span_of(scrutinee));
                block = self.expr_into(Place::local(value), block, scrutinee);
            }
            self.promoted_bases.push(scrutinee);
        }
        self.as_place(block, scrutinee, mutable)
    }

    /// Tests and binds `pat`: on success to `yes` (bindings done), else to `no`.
    pub(crate) fn test_and_bind(
        &mut self,
        block: BasicBlock,
        pat: PatId,
        place: Place,
        yes: BasicBlock,
        no: BasicBlock,
    ) {
        let mut next = block;
        let span = self.hir.pat(pat).span;
        self.declare_bindings(pat);
        for choices in self.alternatives(pat, false) {
            let fail = self.new_block();
            let ok = self.test_pattern(next, pat, place.clone(), fail, &choices);
            let ok = self.bind_pattern(ok, pat, place.clone(), &choices);
            self.goto(ok, yes, span);
            next = fail;
        }
        self.goto(next, no, span);
    }

    /// Binds an irrefutable pattern (`let`, parameters).
    pub(crate) fn bind_irrefutable(
        &mut self,
        block: BasicBlock,
        pat: PatId,
        place: Place,
    ) -> BasicBlock {
        let yes = self.new_block();
        let no = self.new_block();
        self.test_and_bind(block, pat, place, yes, no);
        self.terminate(no, TerminatorKind::Unreachable, self.hir.pat(pat).span);
        yes
    }

    /// `let x;`: the variables exist, unassigned.
    pub(crate) fn declare_unassigned(&mut self, block: BasicBlock, pat: PatId) {
        self.declare_bindings(pat);
        if self.facts.is_some() {
            let mut locals = Vec::new();
            self.collect_locals(pat, &mut locals);
            for local in locals {
                let (place, span) = (self.var_place(local), self.hir.local(local).span);
                self.push(block, StatementKind::StorageLive(place.local), span);
            }
        }
    }

    /// Makes the variables of a pattern.
    pub(crate) fn declare_bindings(&mut self, pat: PatId) {
        let mut locals = Vec::new();
        self.collect_locals(pat, &mut locals);
        for l in locals {
            let _ = self.var_place(l);
        }
    }

    fn collect_locals(&self, pat: PatId, out: &mut Vec<hir::LocalId>) {
        if let PatKind::Binding { local, .. } = &self.hir.pat(pat).kind {
            out.push(*local);
        }
        for p in self.hir.pat_children(pat) {
            self.collect_locals(p, out);
        }
    }

    /// Every combination of choices at the or-patterns in `pat`, in the order they're tried:
    /// the leftmost or-pattern changes last. One that binds nothing is only tested, unless
    /// a guard must run for each choice.
    fn alternatives(&self, pat: PatId, guarded: bool) -> Vec<Choices> {
        let mut out = vec![Choices::default()];
        self.expand(pat, guarded, &mut out);
        out
    }

    fn expand(&self, pat: PatId, guarded: bool, acc: &mut Vec<Choices>) {
        if let PatKind::Or(alts) = &self.hir.pat(pat).kind {
            let mut locals = Vec::new();
            self.collect_locals(pat, &mut locals);
            if locals.is_empty() && !guarded {
                return;
            }
            let mut result = Vec::new();
            for before in std::mem::take(acc) {
                for (i, &a) in alts.iter().enumerate() {
                    let mut chosen = before.clone();
                    chosen.insert(pat, i);
                    let mut branch = vec![chosen];
                    self.expand(a, guarded, &mut branch);
                    result.extend(branch);
                }
            }
            *acc = result;
            return;
        }
        for c in self.hir.pat_children(pat) {
            self.expand(c, guarded, acc);
        }
    }

    /// The place a pattern matches after its implicit dereferences: through references
    /// (match ergonomics) and with `deref_patterns` through smart pointers.
    fn adjusted_place(
        &mut self,
        mut block: BasicBlock,
        pat: PatId,
        mut place: Place,
    ) -> (BasicBlock, Place) {
        let peeled = self.tr.pat_adjustments.get(&pat).cloned();
        let peeled = peeled.unwrap_or_default();
        for (i, &ty) in peeled.iter().enumerate() {
            let target = peeled.get(i + 1).copied();
            let target = target.map_or_else(|| self.pat_ty(pat), |t| self.norm(t));
            (block, place) = self.deref_matched(block, pat, place, self.norm(ty), target);
        }
        (block, place)
    }

    /// `*place` for a pattern: a smart pointer's `deref`, or `deref_mut` when a binding in
    /// `pat` needs to write.
    fn deref_matched(
        &mut self,
        block: BasicBlock,
        pat: PatId,
        place: Place,
        ty: Ty,
        target: Ty,
    ) -> (BasicBlock, Place) {
        let method = self
            .tcx
            .lang_item("deref")
            .and_then(|t| self.tcx.assoc_item(t, urc_span::sym::deref, true));
        match (*ty.kind(), method) {
            (TyKind::Adt(d, _), Some(method)) if !self.tcx.adt_def(d).is_box => {
                let mutable = self.tr.pat_has_ref_mut(self.hir, pat);
                let span = self.hir.pat(pat).span;
                let args = Args::from_tys(&[ty]);
                self.overloaded_deref(block, place, method, args, mutable, target, span)
            }
            _ => (block, place.deref()),
        }
    }

    /// The type of the place `pat` is matched against, before implicit dereferences.
    fn matched_ty(&self, pat: PatId) -> Ty {
        let peeled = self.tr.pat_adjustments.get(&pat).and_then(|p| p.first());
        peeled.map_or_else(|| self.pat_ty(pat), |&t| self.norm(t))
    }

    fn pat_ty(&self, pat: PatId) -> Ty {
        self.norm(self.tr.pat_ty(pat))
    }

    /// The type of field `i` of the (adjusted) type a struct-like pattern matches.
    fn field_ty(&self, parent: Ty, variant: usize, i: usize) -> Ty {
        match *parent.kind() {
            TyKind::Adt(d, args) => {
                let adt = self.tcx.adt_def(d);
                adt.variants
                    .get(variant)
                    .and_then(|v| v.fields.get(i))
                    // Generic fields still need the enclosing body's bounds.
                    // Erasing them first can turn `I::Item` into an error even
                    // though `I: IntoIterator` is in scope.
                    .map_or(Ty::ERROR, |f| self.norm(f.ty.subst(args)))
            }
            TyKind::Tuple(ts) => ts.as_slice().get(i).copied().unwrap_or(Ty::ERROR),
            _ => Ty::ERROR,
        }
    }

    /// Indices of the fields a tuple-like pattern's subpatterns match, around a `..`.
    fn seq_indices(n_pats: usize, rest: Option<usize>, n_fields: usize) -> Vec<usize> {
        match rest {
            None => (0..n_pats).collect(),
            Some(pos) => (0..n_pats)
                .map(|i| if i < pos { i } else { n_fields - (n_pats - i) })
                .collect(),
        }
    }

    fn n_fields(&self, ty: Ty, variant: usize) -> usize {
        match *ty.kind() {
            TyKind::Adt(d, _) => self
                .tcx
                .adt_def(d)
                .variants
                .get(variant)
                .map_or(0, |v| v.fields.len()),
            TyKind::Tuple(ts) => ts.as_slice().len(),
            _ => 0,
        }
    }

    /// Emits the tests of `pat` against `place`; returns the block where they all passed.
    fn test_pattern(
        &mut self,
        block: BasicBlock,
        pat: PatId,
        place: Place,
        fail: BasicBlock,
        choices: &Choices,
    ) -> BasicBlock {
        let (block, place) = self.adjusted_place(block, pat, place);
        let ty = self.pat_ty(pat);
        let span = self.hir.pat(pat).span;
        match &self.hir.pat(pat).kind.clone() {
            PatKind::Wild | PatKind::Never | PatKind::Err => block,
            PatKind::Binding { sub, .. } => match sub {
                Some(s) => self.test_pattern(block, *s, place, fail, choices),
                None => block,
            },
            PatKind::Or(alts) => {
                if let Some(&i) = choices.get(&pat) {
                    return self.test_pattern(block, alts[i], place, fail, choices);
                }
                let matched = self.new_block();
                let mut next = block;
                for (i, &alt) in alts.iter().enumerate() {
                    let other = match i + 1 == alts.len() {
                        true => fail,
                        false => self.new_block(),
                    };
                    let ok = self.test_pattern(next, alt, place.clone(), other, choices);
                    self.goto(ok, matched, span);
                    next = other;
                }
                matched
            }
            PatKind::Tuple { pats, rest } => {
                let idx = Self::seq_indices(pats.len(), *rest, self.n_fields(ty, 0));
                let mut b = block;
                for (&sp, &fi) in pats.iter().zip(&idx) {
                    let fty = self.field_ty(ty, 0, fi);
                    b = self.test_pattern(b, sp, place.field(fi as u32, fty), fail, choices);
                }
                b
            }
            PatKind::TupleStruct { pats, rest, .. } => {
                let (b, vplace, v) = self.test_variant(block, pat, place, ty, fail, span);
                let idx = Self::seq_indices(pats.len(), *rest, self.n_fields(ty, v));
                let mut b = b;
                for (&sp, &fi) in pats.iter().zip(&idx) {
                    let fty = self.field_ty(ty, v, fi);
                    b = self.test_pattern(b, sp, vplace.field(fi as u32, fty), fail, choices);
                }
                b
            }
            PatKind::Struct { fields, .. } => {
                let (b, vplace, v) = self.test_variant(block, pat, place, ty, fail, span);
                let indices = self.tr.pat_fields.get(&pat).cloned().unwrap_or_default();
                let mut b = b;
                for (f, &fi) in fields.iter().zip(&indices) {
                    if fi == usize::MAX {
                        continue;
                    }
                    let fty = self.field_ty(ty, v, fi);
                    b = self.test_pattern(b, f.pat, vplace.field(fi as u32, fty), fail, choices);
                }
                b
            }
            PatKind::Path(_) => {
                if let Some(&(d, args)) = self.tr.pat_consts.get(&pat) {
                    let c = Operand::constant(ty, ConstValue::Item(d, args));
                    return self.test_eq(block, place, ty, c, fail, span);
                }
                let (b, _, _) = self.test_variant(block, pat, place, ty, fail, span);
                b
            }
            PatKind::Lit(e) => {
                let (b, o) = self.as_operand(block, *e);
                self.test_eq(b, place, ty, o, fail, span)
            }
            PatKind::Range { lo, hi, end } => {
                let mut b = block;
                if let Some(lo) = lo {
                    let (nb, lo_op) = self.as_operand(b, *lo);
                    b = nb;
                    b = self.test_cmp(
                        b,
                        BinOp::Ge,
                        Operand::Copy(place.clone()),
                        lo_op,
                        fail,
                        span,
                    );
                }
                if let Some(hi) = hi {
                    let (nb, hi_op) = self.as_operand(b, *hi);
                    b = nb;
                    let op = if matches!(end, RangeEnd::Included(_)) {
                        BinOp::Le
                    } else {
                        BinOp::Lt
                    };
                    b = self.test_cmp(b, op, Operand::Copy(place.clone()), hi_op, fail, span);
                }
                b
            }
            PatKind::Box(s) | PatKind::Ref(s, _) => {
                self.test_pattern(block, *s, place.deref(), fail, choices)
            }
            PatKind::Deref(s) => {
                let target = self.matched_ty(*s);
                let (block, place) = self.deref_matched(block, *s, place, ty, target);
                self.test_pattern(block, *s, place, fail, choices)
            }
            PatKind::Slice {
                before,
                rest,
                after,
                has_rest,
            } => {
                let (elem, array_len) = match *ty.kind() {
                    TyKind::Array(e, n) => (e, n.try_to_usize()),
                    TyKind::Slice(e) => (e, None),
                    _ => (Ty::ERROR, None),
                };
                let min = (before.len() + after.len()) as u64;
                let mut b = block;
                if array_len.is_none() {
                    // Slices: the length must fit.
                    let len = self.temp(Ty::USIZE, span);
                    self.assign(b, Place::local(len), Rvalue::Len(place.clone()), span);
                    let op = if *has_rest { BinOp::Ge } else { BinOp::Eq };
                    b = self.test_cmp(
                        b,
                        op,
                        Operand::Copy(Place::local(len)),
                        Operand::constant(Ty::USIZE, ConstValue::Scalar(min as u128)),
                        fail,
                        span,
                    );
                }
                for (i, &sp) in before.iter().enumerate() {
                    let p = place.project(PlaceElem::ConstantIndex {
                        offset: i as u64,
                        min_length: min,
                        from_end: false,
                    });
                    b = self.test_pattern(b, sp, p, fail, choices);
                }
                for (i, &sp) in after.iter().enumerate() {
                    let from_end = (after.len() - i) as u64;
                    let p = match array_len {
                        Some(n) => place.project(PlaceElem::ConstantIndex {
                            offset: n - from_end,
                            min_length: min,
                            from_end: false,
                        }),
                        None => place.project(PlaceElem::ConstantIndex {
                            offset: from_end,
                            min_length: min,
                            from_end: true,
                        }),
                    };
                    b = self.test_pattern(b, sp, p, fail, choices);
                }
                let _ = (elem, rest);
                b
            }
        }
    }

    /// For enums: tests the discriminant. Returns the block, the place viewed as the
    /// variant, and the variant index.
    fn test_variant(
        &mut self,
        block: BasicBlock,
        pat: PatId,
        place: Place,
        ty: Ty,
        fail: BasicBlock,
        span: Span,
    ) -> (BasicBlock, Place, usize) {
        let (_, v) = self
            .tr
            .variant_of_pat(pat)
            .unwrap_or((urc_hir::DefId(0), 0));
        let TyKind::Adt(d, _) = *ty.kind() else {
            return (block, place, v);
        };
        let adt = self.tcx.adt_def(d);
        if !adt.is_enum() {
            return (block, place, v);
        }
        let discrs = crate::discriminants(self.tcx, &adt);
        let dty = crate::discriminant_ty(&adt);
        let dval = discrs.get(v).copied().unwrap_or(0);
        let t = self.temp(dty, span);
        self.assign(
            block,
            Place::local(t),
            Rvalue::Discriminant(place.clone()),
            span,
        );
        let ok = self.new_block();
        let bits = (dval as u128) & crate::build::expr::mask_of(dty, self.tcx.pointer_width);
        self.terminate(
            block,
            TerminatorKind::SwitchInt {
                discr: Operand::Move(Place::local(t)),
                targets: vec![(bits, ok)],
                otherwise: fail,
            },
            span,
        );
        (ok, place.project(PlaceElem::Downcast(v as u32)), v)
    }

    fn test_eq(
        &mut self,
        block: BasicBlock,
        place: Place,
        ty: Ty,
        value: Operand,
        fail: BasicBlock,
        span: Span,
    ) -> BasicBlock {
        let (place, ty) = if matches!(ty.kind(), TyKind::Str | TyKind::Slice(_)) {
            // Reached through a smart pointer (`deref_patterns`); the literal is a reference.
            let reference = Ty::reference(ty, Mutability::Not);
            let r = self.temp(reference, span);
            let borrow = Rvalue::Ref(Mutability::Not, place);
            self.assign(block, Place::local(r), borrow, span);
            (Place::local(r), reference)
        } else {
            (place, ty)
        };
        let bytes = matches!(ty.kind(),TyKind::Ref(inner,_) if matches!(inner.kind(),TyKind::Str)
            || matches!(inner.kind(),TyKind::Slice(t)|TyKind::Array(t,_) if *t==Ty::U8));
        if !bytes && !ty.is_scalar() {
            let eq = self.tcx.lang_item("eq").and_then(|trait_| {
                self.tcx
                    .assoc_item(trait_, urc_span::Symbol::intern("eq"), true)
            });
            let Some(eq) = eq else {
                self.emit(
                    urc_span::Diag::error("constant pattern equality requires PartialEq")
                        .span(span, ""),
                );
                return block;
            };
            let reference = Ty::reference(ty, Mutability::Not);
            let rhs = self.temp(ty, span);
            let lhs_ref = self.temp(reference, span);
            let rhs_ref = self.temp(reference, span);
            let result = self.temp(Ty::BOOL, span);
            self.assign(block, Place::local(rhs), Rvalue::Use(value), span);
            self.assign(
                block,
                Place::local(lhs_ref),
                Rvalue::Ref(Mutability::Not, place),
                span,
            );
            self.assign(
                block,
                Place::local(rhs_ref),
                Rvalue::Ref(Mutability::Not, Place::local(rhs)),
                span,
            );
            let next = self.emit_call(
                block,
                Place::local(result),
                Operand::constant(
                    Ty::fn_def(eq, Args::from_tys(&[ty, ty])),
                    ConstValue::ZeroSized,
                ),
                vec![
                    Operand::Move(Place::local(lhs_ref)),
                    Operand::Move(Place::local(rhs_ref)),
                ],
                span,
            );
            return self.test_boolean(
                next,
                Rvalue::Use(Operand::Move(Place::local(result))),
                fail,
                span,
            );
        }
        let rv = if bytes {
            Rvalue::BytesEq(Operand::Copy(place), value)
        } else {
            Rvalue::BinaryOp(BinOp::Eq, Operand::Copy(place), value)
        };
        self.test_boolean(block, rv, fail, span)
    }

    fn test_cmp(
        &mut self,
        block: BasicBlock,
        op: BinOp,
        l: Operand,
        r: Operand,
        fail: BasicBlock,
        span: Span,
    ) -> BasicBlock {
        self.test_boolean(block, Rvalue::BinaryOp(op, l, r), fail, span)
    }

    fn test_boolean(
        &mut self,
        block: BasicBlock,
        rv: Rvalue,
        fail: BasicBlock,
        span: Span,
    ) -> BasicBlock {
        let t = self.temp(Ty::BOOL, span);
        self.assign(block, Place::local(t), rv, span);
        let ok = self.new_block();
        self.terminate(
            block,
            TerminatorKind::SwitchInt {
                discr: Operand::Move(Place::local(t)),
                targets: vec![(0, fail)],
                otherwise: ok,
            },
            span,
        );
        ok
    }

    /// Binds the variables of a pattern known to match.
    fn bind_pattern(
        &mut self,
        block: BasicBlock,
        pat: PatId,
        place: Place,
        choices: &Choices,
    ) -> BasicBlock {
        self.bind_pattern_inner(block, pat, place, choices, &mut None)
    }

    fn bind_pattern_inner(
        &mut self,
        block: BasicBlock,
        pat: PatId,
        place: Place,
        choices: &Choices,
        guard_aliases: &mut GuardAliases,
    ) -> BasicBlock {
        let (block, place) = self.adjusted_place(block, pat, place);
        let ty = self.pat_ty(pat);
        let span = self.hir.pat(pat).span;
        match &self.hir.pat(pat).kind.clone() {
            PatKind::Binding { local, sub, .. } => {
                // What `x @ S { y, .. }` copies out of the value goes before that moves.
                let block = match sub {
                    Some(s) => {
                        self.bind_pattern_inner(block, *s, place.clone(), choices, guard_aliases)
                    }
                    None => block,
                };
                let mode = self
                    .tr
                    .binding_modes
                    .get(&pat)
                    .copied()
                    .unwrap_or(BindingMode::Value { mutable: false });
                if matches!(mode, BindingMode::Value { .. })
                    && let Some(aliases) = guard_aliases
                {
                    // During a guard the binding denotes the matched place;
                    // there is no second owner to clean up if this arm fails.
                    let previous = self.var_map.insert(*local, place.clone());
                    aliases.push((*local, previous));
                } else {
                    let dest = self.var_place(*local);
                    match mode {
                        BindingMode::Value { .. } => {
                            let op = self.operand_from_place(place.clone(), ty);
                            self.assign(block, dest, Rvalue::Use(op), span);
                        }
                        BindingMode::Ref { mutable } => {
                            let m = if mutable {
                                Mutability::Mut
                            } else {
                                Mutability::Not
                            };
                            self.assign(block, dest, Rvalue::Ref(m, place.clone()), span);
                        }
                    }
                }
                block
            }
            PatKind::Or(alts) => {
                // One without a choice binds nothing.
                let Some(&i) = choices.get(&pat) else {
                    return block;
                };
                self.bind_pattern_inner(block, alts[i], place, choices, guard_aliases)
            }
            PatKind::Tuple { pats, rest } => {
                let idx = Self::seq_indices(pats.len(), *rest, self.n_fields(ty, 0));
                let mut b = block;
                for (&sp, &fi) in pats.iter().zip(&idx) {
                    let fty = self.field_ty(ty, 0, fi);
                    b = self.bind_pattern_inner(
                        b,
                        sp,
                        place.field(fi as u32, fty),
                        choices,
                        guard_aliases,
                    );
                }
                b
            }
            PatKind::TupleStruct { pats, rest, .. } => {
                let (vplace, v) = self.variant_place(pat, place, ty);
                let idx = Self::seq_indices(pats.len(), *rest, self.n_fields(ty, v));
                let mut b = block;
                for (&sp, &fi) in pats.iter().zip(&idx) {
                    let fty = self.field_ty(ty, v, fi);
                    b = self.bind_pattern_inner(
                        b,
                        sp,
                        vplace.field(fi as u32, fty),
                        choices,
                        guard_aliases,
                    );
                }
                b
            }
            PatKind::Struct { fields, .. } => {
                let (vplace, v) = self.variant_place(pat, place, ty);
                let indices = self.tr.pat_fields.get(&pat).cloned().unwrap_or_default();
                let mut b = block;
                for (f, &fi) in fields.iter().zip(&indices) {
                    if fi == usize::MAX {
                        continue;
                    }
                    let fty = self.field_ty(ty, v, fi);
                    b = self.bind_pattern_inner(
                        b,
                        f.pat,
                        vplace.field(fi as u32, fty),
                        choices,
                        guard_aliases,
                    );
                }
                b
            }
            PatKind::Deref(s) => {
                let target = self.matched_ty(*s);
                let (block, place) = self.deref_matched(block, *s, place, ty, target);
                self.bind_pattern_inner(block, *s, place, choices, guard_aliases)
            }
            PatKind::Box(s) | PatKind::Ref(s, _) => {
                self.bind_pattern_inner(block, *s, place.deref(), choices, guard_aliases)
            }
            PatKind::Slice {
                before,
                rest,
                after,
                ..
            } => {
                let array_len = match *ty.kind() {
                    TyKind::Array(_, n) => n.try_to_usize(),
                    _ => None,
                };
                let min = (before.len() + after.len()) as u64;
                let mut b = block;
                for (i, &sp) in before.iter().enumerate() {
                    let p = place.project(PlaceElem::ConstantIndex {
                        offset: i as u64,
                        min_length: min,
                        from_end: false,
                    });
                    b = self.bind_pattern_inner(b, sp, p, choices, guard_aliases);
                }
                if let Some(r) = rest {
                    let p = place.project(PlaceElem::Subslice {
                        from: before.len() as u64,
                        to: after.len() as u64,
                        from_end: array_len.is_none(),
                    });
                    b = self.bind_pattern_inner(b, *r, p, choices, guard_aliases);
                }
                for (i, &sp) in after.iter().enumerate() {
                    let from_end = (after.len() - i) as u64;
                    let p = match array_len {
                        Some(n) => place.project(PlaceElem::ConstantIndex {
                            offset: n - from_end,
                            min_length: min,
                            from_end: false,
                        }),
                        None => place.project(PlaceElem::ConstantIndex {
                            offset: from_end,
                            min_length: min,
                            from_end: true,
                        }),
                    };
                    b = self.bind_pattern_inner(b, sp, p, choices, guard_aliases);
                }
                b
            }
            _ => block,
        }
    }

    fn variant_place(&self, pat: PatId, place: Place, ty: Ty) -> (Place, usize) {
        let (_, v) = self
            .tr
            .variant_of_pat(pat)
            .unwrap_or((urc_hir::DefId(0), 0));
        if let TyKind::Adt(d, _) = *ty.kind()
            && self.tcx.adt_def(d).is_enum()
        {
            return (place.project(PlaceElem::Downcast(v as u32)), v);
        }
        (place, v)
    }
}
