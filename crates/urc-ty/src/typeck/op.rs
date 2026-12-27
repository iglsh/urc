//! Operators and casts.

use super::{Callee, Expectation, FnCtxt};
use crate::traits::Eval;
use crate::ty::*;
use urc_hir::{BinOpKind, DefId, ExprId, Mutability, UnOp};
use urc_span::{Diag, Span, Symbol};

fn op_lang(op: BinOpKind) -> (&'static str, &'static str) {
    use BinOpKind::*;
    match op {
        Add => ("add", "add"),
        Sub => ("sub", "sub"),
        Mul => ("mul", "mul"),
        Div => ("div", "div"),
        Rem => ("rem", "rem"),
        BitAnd => ("bitand", "bitand"),
        BitOr => ("bitor", "bitor"),
        BitXor => ("bitxor", "bitxor"),
        Shl => ("shl", "shl"),
        Shr => ("shr", "shr"),
        Eq => ("eq", "eq"),
        Ne => ("eq", "ne"),
        Lt => ("partial_ord", "lt"),
        Le => ("partial_ord", "le"),
        Gt => ("partial_ord", "gt"),
        Ge => ("partial_ord", "ge"),
        And | Or => ("", ""),
    }
}

fn assign_op_lang(op: BinOpKind) -> (&'static str, &'static str) {
    use BinOpKind::*;
    match op {
        Add => ("add_assign", "add_assign"),
        Sub => ("sub_assign", "sub_assign"),
        Mul => ("mul_assign", "mul_assign"),
        Div => ("div_assign", "div_assign"),
        Rem => ("rem_assign", "rem_assign"),
        BitAnd => ("bitand_assign", "bitand_assign"),
        BitOr => ("bitor_assign", "bitor_assign"),
        BitXor => ("bitxor_assign", "bitxor_assign"),
        Shl => ("shl_assign", "shl_assign"),
        Shr => ("shr_assign", "shr_assign"),
        _ => ("", ""),
    }
}

/// Can the built-in operator apply to these (shallowly resolved) types?
pub(super) fn builtin_binop(op: BinOpKind, l: Ty, r: Ty) -> bool {
    let int = |t: Ty| t.is_integral();
    let num = |t: Ty| t.is_numeric();
    let same_kind = |a: Ty, b: Ty| (int(a) && int(b)) || (a.is_float() && b.is_float()) || (a == b);
    use BinOpKind::*;
    match op {
        Add | Sub | Mul | Div | Rem => num(l) && num(r) && same_kind(l, r),
        BitAnd | BitOr | BitXor => (int(l) && int(r)) || (l == Ty::BOOL && r == Ty::BOOL),
        Shl | Shr => int(l) && int(r),
        Eq | Ne | Lt | Le | Gt | Ge => {
            (num(l) && num(r) && same_kind(l, r))
                || (l == r && (l.is_scalar() || matches!(l.kind(), TyKind::RawPtr(..))))
                || (matches!(l.kind(), TyKind::RawPtr(..))
                    && matches!(r.kind(), TyKind::RawPtr(..)))
        }
        And | Or => l == Ty::BOOL && r == Ty::BOOL,
    }
}

impl<'a, 'h> FnCtxt<'a, 'h> {
    pub(crate) fn check_binop(
        &self,
        e: ExprId,
        op: BinOpKind,
        l: ExprId,
        r: ExprId,
        expected: Expectation,
    ) -> Ty {
        let span = self.span(e);
        if matches!(op, BinOpKind::And | BinOpKind::Or) {
            self.check_expr_has_type(l, Ty::BOOL);
            let d = self.diverges.get();
            self.check_expr_has_type(r, Ty::BOOL);
            // The right side may not run: it doesn't make the expression diverge.
            self.diverges.set(d);
            return Ty::BOOL;
        }
        let lt = self.check_expr_with(l, Expectation::None);
        // Integer shifts preserve the left operand's type, even when the
        // right operand is a reference and uses a forwarding trait impl.
        // Constrain an inferred integer before selecting that impl, rather
        // than letting numeric fallback choose i32 for `1 << &width`.
        if matches!(op, BinOpKind::Shl | BinOpKind::Shr)
            && matches!(self.shallow(lt).kind(), TyKind::Infer(InferTy::IntVar(_)))
            && let Some(hint) = expected.only_has_type()
            && self.shallow(hint).is_integral()
        {
            let _ = self.infcx.unify(lt, hint);
        }
        let lt_s = self.structurally_resolve(lt);
        let rhs_hint = if (lt_s.is_numeric() && !matches!(op, BinOpKind::Shl | BinOpKind::Shr))
            || (op.is_comparison() && lt_s.is_scalar())
        {
            Expectation::HasType(lt_s)
        } else if op.is_comparison() {
            // A homogeneous impl can provide context for constructor coercions
            // such as `Option<&u8> == Some(&mut u8)`. Heterogeneous impls leave
            // their RHS parameters open, so they must not inherit the LHS type.
            let (lang, _) = op_lang(op);
            let hint = self.tcx.lang_item(lang).and_then(|trait_| {
                self.infcx.probe(|| {
                    let rhs = self.next_ty_var(span);
                    let tr = TraitRef::new(trait_, Args::from_tys(&[lt_s, rhs]));
                    if matches!(self.solver().select(tr), crate::traits::SelectResult::Ok(_)) {
                        let rhs = self.resolve(rhs);
                        if !rhs.has_infer() {
                            return Some(rhs);
                        }
                    }
                    None
                })
            });
            hint.map(Expectation::HasType).unwrap_or(Expectation::None)
        } else {
            Expectation::None
        };
        let rt = self.check_expr_with(r, rhs_hint);
        let rt_s = self.structurally_resolve(rt);
        if lt_s.is_error() || rt_s.is_error() {
            return Ty::ERROR;
        }
        if builtin_binop(op, lt_s, rt_s) {
            if !matches!(op, BinOpKind::Shl | BinOpKind::Shr) {
                if let (TyKind::RawPtr(a, m1), TyKind::RawPtr(b, m2)) = (lt_s.kind(), rt_s.kind()) {
                    self.demand_eq(self.span(r), *a, *b);
                    if m1 != m2 {
                        let target = Ty::ptr(*a, Mutability::Not);
                        if *m1 == Mutability::Mut {
                            let _ = self.try_coerce(l, lt_s, target);
                        }
                        if *m2 == Mutability::Mut {
                            let _ = self.try_coerce(r, rt_s, target);
                        }
                    }
                } else {
                    self.demand_eq(self.span(r), lt_s, rt_s);
                }
            }
            return if op.is_comparison() { Ty::BOOL } else { lt_s };
        }
        let result = self.check_overloaded_binop(e, op, r, lt, rt, span);
        // A crate that brings its own operators gives them a meaning of their own.
        let from_core = (self.tcx.lang_item(op_lang(op).0))
            .is_some_and(|trait_| !self.tcx.hir.is_local(trait_));
        if from_core
            && !result.is_error()
            && let Some(left) = self.demand_operands_behind_refs(op, r, lt_s, rt_s)
            && !op.is_comparison()
        {
            self.demand_eq(span, left, result);
        }
        result
    }

    /// `5.0 + &6.0f32` goes through an impl, but its operands' types are as tied to each other
    /// as those of the built-in operator, so inference can use that. The left one's, if so.
    fn demand_operands_behind_refs(&self, op: BinOpKind, r: ExprId, lt: Ty, rt: Ty) -> Option<Ty> {
        let behind = |ty: Ty| match *ty.kind() {
            TyKind::Ref(inner, Mutability::Not) => self.structurally_resolve(inner),
            _ => ty,
        };
        let (left, right) = (behind(lt), behind(rt));
        if (left, right) == (lt, rt) || !builtin_binop(op, left, right) {
            return None;
        }
        if !matches!(op, BinOpKind::Shl | BinOpKind::Shr) {
            self.demand_eq(self.span(r), left, right);
        }
        Some(left)
    }

    fn check_overloaded_binop(
        &self,
        e: ExprId,
        op: BinOpKind,
        r: ExprId,
        lt: Ty,
        mut rt: Ty,
        span: Span,
    ) -> Ty {
        let (lang, method) = op_lang(op);
        let Some(trait_) = self.tcx.lang_item(lang) else {
            self.report_binop(op, lt, rt, span);
            return Ty::ERROR;
        };
        let mut args = Args::from_tys(&[lt, rt]);
        let mut tr = TraitRef::new(trait_, args);
        if self.evaluate(Predicate::Trait(tr)) == Eval::Fails {
            let coerced = self.coerce_operand(trait_, lt, r, rt);
            if let Some(coerced) = coerced {
                rt = coerced;
                args = Args::from_tys(&[lt, rt]);
                tr = TraitRef::new(trait_, args);
            }
        }
        if self.evaluate(Predicate::Trait(tr)) == Eval::Fails {
            let any = TraitRef::new(trait_, Args::from_tys(&[lt, self.next_ty_var(span)]));
            if self.evaluate(Predicate::Trait(any)) == Eval::Fails {
                self.report_binop(op, lt, rt, span);
            } else {
                self.report_operands(op, lt, rt, span);
            }
            return Ty::ERROR;
        }
        self.register(Predicate::Trait(tr), span);
        if let Some(m) = self.tcx.assoc_item(trait_, Symbol::intern(method), true) {
            self.r
                .borrow_mut()
                .overloaded
                .insert(e, Callee { def: m, args });
        }
        if op.is_comparison() {
            return Ty::BOOL;
        }
        let Some(output) = self.tcx.assoc_item(trait_, urc_span::sym::Output, false) else {
            return Ty::ERROR;
        };
        self.normalize(Ty::new(TyKind::Alias(
            AliasKind::Projection,
            AliasTy {
                def: output,
                args,
                index: 0,
            },
        )))
    }

    /// Coerces the right operand to what the operator takes for the left one, if that's only one
    /// type.
    fn coerce_operand(&self, trait_: DefId, lt: Ty, r: ExprId, rt: Ty) -> Option<Ty> {
        let coerced = self.attempt(|| {
            let taken = if rt == Ty::NEVER {
                lt
            } else {
                let taken = self.next_ty_var(self.span(r));
                let tr = TraitRef::new(trait_, Args::from_tys(&[lt, taken]));
                let crate::traits::SelectResult::Ok(selection) = self.solver().select(tr) else {
                    return Err(());
                };
                // `&A: PartialOrd<&B>` leaves it to `A: PartialOrd<B>` what `B` is.
                self.solver().solve_now(selection.nested);
                self.resolve(taken)
            };
            if taken.is_ty_var() {
                return Err(());
            }
            self.try_coerce(r, rt, taken).map_err(|_| ())?;
            Ok(taken)
        });
        coerced.ok()
    }

    /// The operator takes something else on the right.
    fn report_operands(&self, op: BinOpKind, lt: Ty, rt: Ty, span: Span) {
        let (l, r) = (self.resolve(lt), self.resolve(rt));
        if l.has_errors() || r.has_errors() {
            return;
        }
        let name = |ty| crate::check::type_name(self.tcx, ty);
        let (l, r) = (name(l), name(r));
        use BinOpKind::*;
        let message = match op {
            Eq | Ne | Lt | Le | Gt | Ge => format!("can't compare `{l}` with `{r}`"),
            Add => format!("cannot add `{r}` to `{l}`"),
            Sub => format!("cannot subtract `{r}` from `{l}`"),
            Mul => format!("cannot multiply `{l}` by `{r}`"),
            Div => format!("cannot divide `{l}` by `{r}`"),
            Rem => format!("cannot calculate the remainder of `{l}` divided by `{r}`"),
            _ => format!("no implementation for `{l} {} {r}`", op.as_str()),
        };
        let label = format!("no implementation for `{l} {} {r}`", op.as_str());
        self.emit(Diag::error(message).code("E0277").span(span, label));
    }

    fn report_binop(&self, op: BinOpKind, lt: Ty, rt: Ty, span: Span) {
        let (l, r) = (self.resolve(lt), self.resolve(rt));
        if l.has_errors() || r.has_errors() {
            return;
        }
        let msg = if op.is_comparison() {
            format!(
                "binary operation `{}` cannot be applied to type `{l}`",
                op.as_str()
            )
        } else {
            format!(
                "cannot apply binary operator `{}` to types `{l}` and `{r}`",
                op.as_str()
            )
        };
        self.emit(Diag::error(msg).code("E0369").span(span, ""));
    }

    pub(crate) fn check_assign_op(&self, e: ExprId, op: BinOpKind, l: ExprId, r: ExprId) -> Ty {
        let span = self.span(e);
        let lt = self.check_expr(l);
        let lt_s = self.structurally_resolve(lt);
        let hint = if lt_s.is_numeric() && !matches!(op, BinOpKind::Shl | BinOpKind::Shr) {
            Expectation::HasType(lt_s)
        } else {
            Expectation::None
        };
        let mut rt = self.check_expr_with(r, hint);
        let rt_s = self.structurally_resolve(rt);
        if lt_s.is_error() || rt_s.is_error() {
            return Ty::UNIT;
        }
        if builtin_binop(op, lt_s, rt_s) {
            if !matches!(op, BinOpKind::Shl | BinOpKind::Shr) {
                self.demand_eq(self.span(r), lt_s, rt_s);
            }
            return Ty::UNIT;
        }
        let (lang, method) = assign_op_lang(op);
        let Some(trait_) = self.tcx.lang_item(lang) else {
            self.report_binop(op, lt, rt, span);
            return Ty::UNIT;
        };
        let mut args = Args::from_tys(&[lt, rt]);
        let mut tr = TraitRef::new(trait_, args);
        if self.evaluate(Predicate::Trait(tr)) == Eval::Fails {
            if let Some(rhs_ty) = self.coerce_operand(trait_, lt, r, rt) {
                rt = rhs_ty;
                args = Args::from_tys(&[lt, rt]);
                tr = TraitRef::new(trait_, args);
            }
        }
        if self.evaluate(Predicate::Trait(tr)) == Eval::Fails {
            self.emit(
                Diag::error(format!(
                    "binary assignment operation `{}=` cannot be applied to type `{}`",
                    op.as_str(),
                    self.resolve(lt)
                ))
                .code("E0368")
                .span(span, ""),
            );
            return Ty::UNIT;
        }
        self.register(Predicate::Trait(tr), span);
        if let Some(m) = self.tcx.assoc_item(trait_, Symbol::intern(method), true) {
            self.r
                .borrow_mut()
                .overloaded
                .insert(e, Callee { def: m, args });
        }
        if !self.tcx.hir.is_local(trait_) {
            self.demand_operands_behind_refs(op, r, lt_s, rt_s);
        }
        Ty::UNIT
    }

    pub(crate) fn check_unop(&self, e: ExprId, op: UnOp, x: ExprId, expected: Expectation) -> Ty {
        let span = self.span(e);
        match op {
            UnOp::Deref => {
                let t = self.check_expr(x);
                let t = self.structurally_resolve(t);
                let inner = match *t.kind() {
                    TyKind::Ref(inner, _) => inner,
                    TyKind::RawPtr(inner, _) => {
                        // `&raw const *pointer` doesn't access anything.
                        if self.raw_borrow_place.get() != Some(e) {
                            self.require_unsafe(span, "dereference of raw pointer");
                        }
                        inner
                    }
                    TyKind::Adt(d, args) if self.tcx.adt_def(d).is_box => args.ty(0),
                    TyKind::Error => Ty::ERROR,
                    _ => {
                        // Overloaded: `*Deref::deref(&x)`.
                        let steps = self.autoderef_steps(t, span);
                        if let Some((target, Some(Some(o)))) = steps.get(1).copied() {
                            self.r.borrow_mut().overloaded.insert(
                                e,
                                Callee {
                                    def: o.method,
                                    args: o.args,
                                },
                            );
                            return target;
                        }
                        let rt = self.resolve(t);
                        if !rt.has_errors() {
                            self.emit(
                                Diag::error(format!("type `{rt}` cannot be dereferenced"))
                                    .code("E0614")
                                    .span(span, ""),
                            );
                        }
                        Ty::ERROR
                    }
                };
                if let Some(h) = expected.only_has_type() {
                    let _ = self.infcx.unify(inner, h);
                }
                inner
            }
            UnOp::Neg | UnOp::Not => {
                let t = self.check_expr_with(x, expected);
                let t = self.structurally_resolve(t);
                let builtin = match op {
                    UnOp::Neg => {
                        t.is_signed()
                            || t.is_float()
                            || matches!(t.kind(), TyKind::Infer(InferTy::IntVar(_)))
                    }
                    _ => t.is_integral() || t == Ty::BOOL,
                };
                if builtin || t.is_error() {
                    // `-5` may turn out to be of a type without negative numbers.
                    if op == UnOp::Neg
                        && t.is_infer()
                        && let Some(neg) = self.tcx.lang_item("neg")
                    {
                        self.register_trait(neg, Args::from_tys(&[t]), span);
                    }
                    return t;
                }
                let (lang, method) = if op == UnOp::Neg {
                    ("neg", "neg")
                } else {
                    ("not", "not")
                };
                let args = Args::from_tys(&[t]);
                let trait_ = self.tcx.lang_item(lang).filter(|&trait_| {
                    self.evaluate(Predicate::Trait(TraitRef::new(trait_, args))) != Eval::Fails
                });
                let Some(trait_) = trait_ else {
                    let t = self.resolve(t);
                    if !t.has_errors() {
                        let op = if op == UnOp::Neg { "-" } else { "!" };
                        self.emit(
                            Diag::error(format!(
                                "cannot apply unary operator `{op}` to type `{t}`"
                            ))
                            .code("E0600")
                            .span(span, ""),
                        );
                    }
                    return Ty::ERROR;
                };
                self.register_trait(trait_, args, span);
                if let Some(m) = self.tcx.assoc_item(trait_, Symbol::intern(method), true) {
                    self.r
                        .borrow_mut()
                        .overloaded
                        .insert(e, Callee { def: m, args });
                }
                let Some(output) = self.tcx.assoc_item(trait_, urc_span::sym::Output, false) else {
                    return Ty::ERROR;
                };
                self.normalize(Ty::new(TyKind::Alias(
                    AliasKind::Projection,
                    AliasTy {
                        def: output,
                        args,
                        index: 0,
                    },
                )))
            }
        }
    }

    pub(crate) fn check_cast(&self, e: ExprId, x: ExprId, from: Ty, to: Ty) {
        // Casts that are coercions (`&T as *const T`, `fn item as fn ptr`): coerce.
        let from_s = self.structurally_resolve(from);
        let to_s = self.structurally_resolve(to);
        let is_numeric = |t: Ty| {
            matches!(
                t.kind(),
                TyKind::Int(_)
                    | TyKind::Uint(_)
                    | TyKind::Float(_)
                    | TyKind::Infer(InferTy::IntVar(_) | InferTy::FloatVar(_))
            )
        };
        let is_fn_to_ptr = matches!(
            (from_s.kind(), to_s.kind()),
            (TyKind::FnDef(..), TyKind::FnPtr(..)) | (TyKind::Closure(..), TyKind::FnPtr(..))
        );
        if is_fn_to_ptr
            || (!from_s.has_infer()
                && !to_s.has_infer()
                && !matches!(
                    (from_s.kind(), to_s.kind()),
                    (TyKind::RawPtr(..), TyKind::RawPtr(..))
                )
                && !is_numeric(from_s)
                && !is_numeric(to_s))
        {
            if self.attempt(|| self.try_coerce(x, from_s, to_s)).is_ok() {
                self.r.borrow_mut().casts.push((e, to_s, to_s));
                return;
            }
        }
        // An integer variable cast to anything: it stays `i32` unless unified elsewhere.
        self.r.borrow_mut().casts.push((e, from, to));
    }

    /// Checks recorded casts once types are known.
    pub(crate) fn check_casts(&self) {
        let casts = self.r.borrow().casts.clone();
        for (e, from, to) in casts {
            let from_s = self.structurally_resolve(from);
            let to_s = self.structurally_resolve(to);
            let f_inner = match from_s.kind() {
                TyKind::RawPtr(f, _) | TyKind::Ref(f, _) => Some(*f),
                _ => None,
            };
            if let (Some(f), TyKind::RawPtr(t, _)) = (f_inner, to_s.kind()) {
                if t.is_ty_var() {
                    let _ = self.infcx.unify(*t, f);
                }
                // An explicit pointer cast may strengthen mutability, so it is
                // not always a coercion. Still relate inferred pointee types,
                // including placeholders nested in slices (`*const [_]`).
                if (f.has_infer() || t.has_infer())
                    && self.infcx.commit_if_ok(|| self.infcx.unify(f, *t)).is_err()
                    && let (TyKind::Ref(array, from_mut), TyKind::RawPtr(_, to_mut)) =
                        (from_s.kind(), to_s.kind())
                    && (*from_mut == Mutability::Mut || *to_mut == Mutability::Not)
                    && let TyKind::Array(elem, _) = *self.structurally_resolve(*array).kind()
                {
                    // `&[T; N] as *const T`: the pointee is the array's element type.
                    let _ = self.infcx.commit_if_ok(|| self.infcx.unify(elem, *t));
                }
            }
            let from = self.resolve(from);
            let to = self.resolve(to);
            if from.has_errors() || to.has_errors() {
                continue;
            }
            let x = match self.body.expr(e).kind {
                urc_hir::ExprKind::Cast(inner, _) => inner,
                _ => e,
            };
            if self.try_coerce(x, from, to).is_ok() {
                continue;
            }
            if from.has_infer() || to.has_infer() {
                continue;
            }
            let is_valid = valid_cast(self, from, to);
            if (!is_valid || self.tcx.validate)
                && let Some(diag) = wrong_cast(self, from, to)
            {
                self.emit(diag.span(self.span(e), ""));
            } else if !is_valid {
                self.emit(
                    Diag::error(format!("non-primitive cast: `{from}` as `{to}`"))
                        .code("E0605")
                        .span(self.span(e), "an `as` expression can only be used to convert between primitive types or to coerce to a specific trait object"),
                );
            }
        }
    }
}

fn valid_cast(fcx: &FnCtxt<'_, '_>, from: Ty, to: Ty) -> bool {
    use TyKind::*;
    if from == to {
        return true;
    }
    let is_int = |t: Ty| matches!(t.kind(), Int(_) | Uint(_));
    let is_num = |t: Ty| matches!(t.kind(), Int(_) | Uint(_) | Float(_));
    match (*from.kind(), *to.kind()) {
        _ if is_num(from) && is_num(to) => true,
        (Bool | Char, _) if is_int(to) => true,
        (Uint(urc_hir::UintTy::U8), Char) => true,
        (RawPtr(..), RawPtr(..)) => true,
        (RawPtr(..), _) if is_int(to) => true,
        (_, RawPtr(..)) if is_int(from) => true,
        (Ref(..), RawPtr(..)) => true,
        (FnDef(..) | FnPtr(_), RawPtr(..)) => true,
        (FnDef(..) | FnPtr(_), _) if is_int(to) => true,
        (FnDef(..), FnPtr(_)) | (Closure(..), FnPtr(_)) => true,
        (Adt(d, _), _) if is_int(to) => {
            let adt = fcx.tcx.adt_def(d);
            adt.is_enum() && adt.variants.iter().all(|v| v.fields.is_empty())
        }
        (Never, _) => true,
        _ => false,
    }
}

/// What's wrong with a cast between simple types that isn't one.
fn wrong_cast(fcx: &FnCtxt<'_, '_>, from: Ty, to: Ty) -> Option<Diag> {
    use TyKind::*;
    let from_name = crate::check::type_name(fcx.tcx, from);
    let to_name = crate::check::type_name(fcx.tcx, to);
    let invalid = || {
        let message = format!("casting `{from_name}` as `{to_name}` is invalid");
        Some(Diag::error(message).code("E0606"))
    };
    let is_int = |t: Ty| matches!(t.kind(), Int(_) | Uint(_));
    // Whether a pointer has metadata, if that's known.
    let is_wide = |pointee: Ty| {
        let tail = fcx.tcx.pointee_tail(pointee)?;
        match tail.kind() {
            Slice(_) | Str | Dynamic(_) => Some(true),
            Param(..) | Alias(..) | Infer(_) | Error => None,
            _ => Some(false),
        }
    };
    match (*from.kind(), *to.kind()) {
        _ if from == to => None,
        (_, Bool) if is_int(from) || matches!(from.kind(), Float(_)) => Some(
            Diag::error(format!("cannot cast `{from_name}` as `bool`"))
                .code("E0054")
                .help("compare with zero instead"),
        ),
        (Bool | Char, Float(_)) => invalid().map(|diag| diag.help("cast through an integer first")),
        (Adt(def, _), Float(_)) if fcx.tcx.adt_def(def).is_enum() => {
            invalid().map(|diag| diag.help("cast through an integer first"))
        }
        (_, Char) if is_int(from) && from != Ty::U8 => Some(
            Diag::error(format!(
                "only `u8` can be cast as `char`, not `{from_name}`"
            ))
            .code("E0604"),
        ),
        (Float(_), RawPtr(..)) | (RawPtr(..) | FnPtr(_), Float(_)) => invalid(),
        (Ref(..), _) if is_int(to) => invalid(),
        (RawPtr(pointee, _), _) if is_int(to) && is_wide(pointee) == Some(true) => invalid(),
        (_, RawPtr(pointee, _)) if is_int(from) && is_wide(pointee) == Some(true) => Some(
            Diag::error(format!(
                "cannot cast `{from_name}` to a pointer that is wide"
            ))
            .code("E0606"),
        ),
        (RawPtr(a, _), RawPtr(b, _)) if is_wide(a) == Some(false) && is_wide(b) == Some(true) => {
            Some(
                Diag::error(format!(
                    "cannot cast thin pointer `{from_name}` to wide pointer `{to_name}`"
                ))
                .code("E0607"),
            )
        }
        (Ref(a, from_mut), RawPtr(b, to_mut)) => {
            if from_mut == Mutability::Not && to_mut == Mutability::Mut {
                return invalid();
            }
            let element = match *a.kind() {
                Array(element, _) => Some(element),
                _ => None,
            };
            if a.has_aliases() || b.has_aliases() || a == b || element == Some(b) {
                return None;
            }
            let simple = |ty: Ty| is_int(ty) || matches!(ty.kind(), Float(_) | Bool | Char);
            (simple(a) && simple(b)).then(invalid)?
        }
        _ => None,
    }
}
