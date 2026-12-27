//! Promotion: `&1` or `&[Some("x")]` borrows a constant that lives forever, not a temporary
//! (rustc's `promote_consts`).

use super::Builder;
use crate::mir::{BinOp, ConstValue, Operand};
use std::sync::Arc;
use urc_hir::{self as hir, BinOpKind, BorrowKind, DefKind, ExprId, ExprKind, Mutability, Res};
use urc_ty::typeck::{Adjust, TypeckResults};
use urc_ty::{Args, Ty, TyKind};

/// What a promoted value must not contain. Decided by the value where it's visible:
/// `None::<String>` has nothing to drop.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Obstacle {
    NeedsDrop,
    InteriorMutability,
}

impl Builder<'_, '_> {
    /// Whether a shared borrow of `e` borrows a promoted constant. `e` counts with its
    /// adjustments if `adjusted`.
    pub(super) fn promotable(&mut self, e: ExprId, adjusted: bool) -> bool {
        (if adjusted {
            self.is_constant(e)
        } else {
            self.is_constant_unadjusted(e)
        }) && !self.has_obstacle(e)
    }

    /// The constant `e`, a part of a constant that isn't one itself, is a part of:
    /// `CONST[i]`. A borrow of the part borrows from the promoted whole.
    pub(super) fn promotable_base(&mut self, e: ExprId) -> Option<ExprId> {
        let mut base = e;
        loop {
            base = match self.hir.expr(base).kind {
                ExprKind::Field(base, _) => base,
                ExprKind::Index(of, ..) if !self.tr.overloaded.contains_key(&base) => of,
                _ => break,
            };
            if self.tr.adjustments.contains_key(&base) {
                return None;
            }
        }
        (base != e && self.promotable(base, false)).then_some(base)
    }

    fn is_constant(&mut self, e: ExprId) -> bool {
        let adjustments = self.adjustments(e);
        let builtin = adjustments.iter().enumerate().all(|(i, a)| match a.kind {
            // Only to borrow again: reading through a reference isn't promoted.
            Adjust::Deref(None) => adjustments
                .get(i + 1)
                .is_some_and(|next| matches!(next.kind, Adjust::Borrow(Mutability::Not))),
            Adjust::Borrow(Mutability::Not)
            | Adjust::Unsize
            | Adjust::ReifyFnPointer
            | Adjust::SafeToUnsafeFnPointer => true,
            _ => false,
        });
        builtin && self.is_constant_unadjusted(e)
    }

    fn is_constant_unadjusted(&mut self, e: ExprId) -> bool {
        let hir = self.hir;
        let overloaded = self.tr.overloaded.contains_key(&e);
        match &hir.expr(e).kind {
            ExprKind::Lit(_) => true,
            ExprKind::Path(path) => {
                let ty = self.expr_ty(e);
                matches!(self.path_operand(e, path, ty), Some(Operand::Constant(c))
                    if matches!(c.kind, ConstValue::Item(..) | ConstValue::ZeroSized))
                    || self.is_unit_constructor(e, path, ty)
            }
            ExprKind::Tuple(items) | ExprKind::Array(items) => {
                items.iter().all(|&item| self.is_constant(item))
            }
            ExprKind::Call(callee, inputs) => {
                let TyKind::FnDef(def, _) = *self.expr_ty(*callee).kind() else {
                    return false;
                };
                let constructor = matches!(
                    self.tcx.hir.def_kind(def),
                    DefKind::Struct | DefKind::Variant
                );
                (constructor || self.is_promotable_function(def))
                    && inputs.iter().all(|&input| {
                        self.is_constant(input) && (constructor || !self.has_obstacle(input))
                    })
            }
            ExprKind::Repeat(inner, _) | ExprKind::Type(inner, _) => self.is_constant(*inner),
            // The address of an allocation isn't known.
            ExprKind::Cast(inner, _) => {
                let from = self.expr_ty_adjusted(*inner);
                let pointer = matches!(
                    from.kind(),
                    TyKind::RawPtr(..) | TyKind::Ref(..) | TyKind::FnDef(..) | TyKind::FnPtr(_)
                );
                !(pointer && self.expr_ty(e).is_integral()) && self.is_constant(*inner)
            }
            ExprKind::AddrOf(BorrowKind::Ref, Mutability::Not, inner) => {
                self.promotable(*inner, true)
            }
            // The rest of a temporary that has to be dropped can't live on either.
            ExprKind::Field(base, _) => self.is_constant(*base) && !self.must_drop(*base),
            // In bounds, or else it must fail when it's evaluated.
            ExprKind::Index(base, index, _) if !overloaded => {
                let length = match *self.expr_ty_adjusted(*base).kind() {
                    TyKind::Array(_, length) => length.try_to_usize(),
                    _ => None,
                };
                let index = match &hir.expr(*index).kind {
                    ExprKind::Lit(literal) => {
                        urc_ty::consteval::parse_int_lit(literal.symbol.as_str())
                    }
                    _ => None,
                };
                matches!((index, length), (Some(index), Some(length)) if index < length as u128)
                    && self.is_constant(*base)
                    && !self.must_drop(*base)
            }
            ExprKind::Unary(hir::UnOp::Neg | hir::UnOp::Not, inner) if !overloaded => {
                self.is_constant(*inner)
            }
            // A division may fail, and then only if it's evaluated.
            ExprKind::Binary(op, left, right) if !overloaded => {
                // Whether two addresses are equal isn't known before linking.
                let left_ty = self.expr_ty(*left);
                if matches!(left_ty.kind(), TyKind::FnPtr(_) | TyKind::RawPtr(..)) {
                    return false;
                }
                let supported = left_ty.is_float()
                    || !matches!(
                        op,
                        BinOpKind::Div | BinOpKind::Rem | BinOpKind::And | BinOpKind::Or
                    ) && !matches!(BinOp::from_hir(*op), BinOp::Shl | BinOp::Shr);
                supported && self.is_constant(*left) && self.is_constant(*right)
            }
            ExprKind::Struct { fields, tail, .. } => {
                let union = matches!(*self.expr_ty(e).kind(), TyKind::Adt(def, _)
                    if self.tcx.adt_def(def).is_union());
                !union
                    && fields.iter().all(|f| self.is_constant(f.expr))
                    && match tail {
                        hir::StructTail::None | hir::StructTail::Defaults => true,
                        hir::StructTail::Base(e) => self.is_constant(*e),
                    }
            }
            _ => false,
        }
    }

    fn is_unit_constructor(&self, e: ExprId, path: &hir::QPath, ty: Ty) -> bool {
        let res = match path {
            hir::QPath::Resolved(_, path) => path.res,
            hir::QPath::TypeRelative(..) => self
                .tr
                .type_dependent
                .get(&e)
                .map_or(Res::Err, |c| Res::Def(self.tcx.hir.def_kind(c.def), c.def)),
            hir::QPath::LangItem(name, _) => self
                .tcx
                .lang_items()
                .get(name)
                .map_or(Res::Err, |&def| Res::Def(self.tcx.hir.def_kind(def), def)),
        };
        if !matches!(
            res,
            Res::Def(
                DefKind::Ctor(_, hir::CtorKind::Const) | DefKind::Variant | DefKind::Struct,
                _
            ) | Res::SelfCtor(_)
        ) {
            return false;
        }
        let TyKind::Adt(def, _) = *ty.kind() else {
            return false;
        };
        let adt = self.tcx.adt_def(def);
        let variant = if adt.is_enum() {
            res.def_id().and_then(|def| adt.variant_index(def))
        } else {
            Some(0)
        };
        variant.is_some_and(|index| adt.variants[index].fields.is_empty())
    }

    /// `const fn`s of the standard library marked `#[rustc_promotable]`.
    fn is_promotable_function(&self, def: hir::DefId) -> bool {
        self.tcx.hir.get_item(def).is_some_and(|item| {
            matches!(&item.kind, hir::ItemKind::Fn(function) if function.sig.is_const)
                && item
                    .attrs
                    .rustc
                    .contains(&urc_span::Symbol::intern("rustc_promotable"))
        })
    }

    fn has_obstacle(&self, e: ExprId) -> bool {
        [Obstacle::NeedsDrop, Obstacle::InteriorMutability]
            .into_iter()
            .any(|obstacle| self.value_has(self.hir, &self.tr, e, obstacle, 0))
    }

    /// Whether a promoted expression has arithmetic of its own that is checked.
    pub(super) fn may_overflow(&self, e: ExprId) -> bool {
        match &self.hir.expr(e).kind {
            ExprKind::Binary(op, left, right) => {
                matches!(op, BinOpKind::Add | BinOpKind::Sub | BinOpKind::Mul)
                    && self.expr_ty(*left).is_integral()
                    || self.may_overflow(*left)
                    || self.may_overflow(*right)
            }
            ExprKind::Unary(hir::UnOp::Neg, inner) => {
                self.expr_ty(e).is_integral()
                    && !matches!(self.hir.expr(*inner).kind, ExprKind::Lit(_))
                    || self.may_overflow(*inner)
            }
            ExprKind::Tuple(items) | ExprKind::Array(items) | ExprKind::Call(_, items) => {
                items.iter().any(|&item| self.may_overflow(item))
            }
            ExprKind::Struct { fields, .. } => fields.iter().any(|f| self.may_overflow(f.expr)),
            ExprKind::Repeat(inner, _)
            | ExprKind::Type(inner, _)
            | ExprKind::Cast(inner, _)
            | ExprKind::Field(inner, _)
            | ExprKind::Index(inner, ..)
            | ExprKind::Unary(_, inner)
            | ExprKind::AddrOf(_, _, inner) => self.may_overflow(*inner),
            _ => false,
        }
    }

    fn must_drop(&self, e: ExprId) -> bool {
        self.value_has(self.hir, &self.tr, e, Obstacle::NeedsDrop, 0)
    }

    /// Whether the value of an expression in `body` may contain the obstacle.
    fn value_has(
        &self,
        body: &hir::Body,
        tr: &Arc<TypeckResults>,
        e: ExprId,
        obstacle: Obstacle,
        depth: u32,
    ) -> bool {
        let ty = crate::normalize_in(self.tcx, body.owner, tr.expr_ty(e));
        if !self.type_may_have(ty, obstacle) {
            return false;
        }
        if depth > 32 || self.type_itself_has(ty, obstacle) {
            return true;
        }
        let any = |items: &[ExprId]| {
            items
                .iter()
                .any(|&item| self.value_has(body, tr, item, obstacle, depth + 1))
        };
        match &body.expr(e).kind {
            ExprKind::Tuple(items) | ExprKind::Array(items) => any(items),
            ExprKind::Repeat(item, _) | ExprKind::Type(item, _) | ExprKind::Cast(item, _) => {
                any(&[*item])
            }
            ExprKind::Struct { fields, tail, .. } => {
                !matches!(tail, hir::StructTail::None)
                    || fields
                        .iter()
                        .any(|f| self.value_has(body, tr, f.expr, obstacle, depth + 1))
            }
            ExprKind::Call(callee, inputs) => {
                let constructor = matches!(*tr.expr_ty(*callee).kind(), TyKind::FnDef(def, _)
                    if matches!(self.tcx.hir.def_kind(def), DefKind::Struct | DefKind::Variant));
                !constructor || any(inputs)
            }
            ExprKind::Block(block, None) if block.stmts.is_empty() => {
                block.tail.is_none_or(|tail| any(&[tail]))
            }
            ExprKind::Path(path) => {
                let res = match path {
                    hir::QPath::Resolved(_, path) => path.res,
                    _ => match tr.type_dependent.get(&e) {
                        Some(callee) => Res::Def(self.tcx.hir.def_kind(callee.def), callee.def),
                        None => return true,
                    },
                };
                match res {
                    // A constant is as good as the expression that defines it.
                    Res::Def(DefKind::Const | DefKind::AssocConst, def) => {
                        let hir = self.tcx.hir;
                        let Some(hir::ItemKind::Const {
                            body: Some(value), ..
                        }) = hir.get_item(def).map(|item| &item.kind)
                        else {
                            return true;
                        };
                        let args = tr.node_args.get(&e).copied().unwrap_or(Args::EMPTY);
                        let in_trait = hir
                            .parent(def)
                            .is_some_and(|parent| hir.def_kind(parent) == DefKind::Trait);
                        if !args.is_empty() || in_trait {
                            return true;
                        }
                        let tr = self.tcx.typeck(*value);
                        let body = hir.body(*value);
                        tr.tainted_by_errors
                            || self.value_has(body, &tr, body.value, obstacle, depth + 1)
                    }
                    // Unit structs and variants.
                    Res::Def(DefKind::Ctor(..) | DefKind::Variant | DefKind::Struct, _)
                    | Res::SelfCtor(_) => false,
                    _ => true,
                }
            }
            _ => true,
        }
    }

    fn type_may_have(&self, ty: Ty, obstacle: Obstacle) -> bool {
        if obstacle == Obstacle::NeedsDrop {
            return crate::layout::LayoutCx::new(self.tcx).needs_drop(ty);
        }
        let Some(freeze) = self.tcx.lang_item("freeze") else {
            return true;
        };
        let infcx = urc_ty::infer::InferCtxt::new(self.tcx);
        let env = urc_ty::traits::ParamEnv::for_item(self.tcx, self.hir.owner);
        let solver =
            urc_ty::traits::Solver::new(self.tcx, &infcx, &env, &urc_ty::traits::NoClosures);
        solver.evaluate(urc_ty::Predicate::Trait(urc_ty::TraitRef::new(
            freeze,
            Args::from_tys(&[ty]),
        ))) != urc_ty::traits::Eval::Holds
    }

    /// Whether every value of an ADT has the obstacle, whatever is in its fields.
    fn type_itself_has(&self, ty: Ty, obstacle: Obstacle) -> bool {
        let TyKind::Adt(def, _) = *ty.kind() else {
            return false;
        };
        match obstacle {
            Obstacle::NeedsDrop => self.tcx.has_drop_impl(def),
            Obstacle::InteriorMutability => ["unsafe_cell", "unsafe_pinned"]
                .iter()
                .any(|name| self.tcx.lang_item(name) == Some(def)),
        }
    }
}
