//! Promotion: `&1` or `&[Some("x")]` borrows a constant that lives forever, not a temporary
//! (rustc's `promote_consts`).

use super::Builder;
use crate::mir::*;
use std::cell::RefCell;
use std::sync::Arc;
use urc_hir::{
    self as hir, BinOpKind, BorrowKind, DefKind, ExprId, ExprKind, Mutability, PatId, Res,
};
use urc_ty::typeck::{Adjust, TypeckResults};
use urc_ty::{Args, Ty, TyCtxt, TyKind};

/// What a promoted value must not contain. Decided by the value where it's visible:
/// `None::<String>` has nothing to drop.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Obstacle {
    NeedsDrop,
    InteriorMutability,
}

/// The value of an operand on which it depends whether an operation can fail.
#[derive(Clone, Copy)]
enum Known {
    /// Its bits.
    Value(u128),
    /// A constant without parameters that is too complex to evaluate here. If it makes the
    /// operation fail, that's an error.
    Constant,
    No,
}

impl Builder<'_, '_> {
    /// Whether a constant matched against `pats` is promoted, as they borrow parts of it.
    pub(super) fn promotable_matched(&mut self, scrutinee: ExprId, pats: &[PatId]) -> bool {
        !self.tr.adjustments.contains_key(&scrutinee)
            && pats.iter().any(|&pat| self.tr.pat_has_ref(self.hir, pat))
            && self.promotable(scrutinee, false)
    }

    /// The value of `e` if it's a literal or the name of a constant.
    fn known(&mut self, e: ExprId) -> Known {
        if self.tr.adjustments.contains_key(&e) {
            return Known::No;
        }
        match &self.hir.expr(e).kind {
            ExprKind::Lit(_) => {}
            ExprKind::Path(path) if self.names_constant(e, path) => {}
            ExprKind::Unary(hir::UnOp::Neg, inner)
                if matches!(self.hir.expr(*inner).kind, ExprKind::Lit(_)) => {}
            _ => return Known::No,
        }
        let ty = self.expr_ty(e);
        match self.tcx.eval_const_argument(self.hir, e, ty) {
            Some(value) => value.try_to_bits().map_or(Known::No, Known::Value),
            None => {
                let args = self.tr.node_args.get(&e).copied();
                let args = args.or_else(|| self.tr.type_dependent.get(&e).map(|c| c.args));
                let generic = args.is_some_and(|args| args.has_params());
                if generic { Known::No } else { Known::Constant }
            }
        }
    }

    fn names_constant(&mut self, e: ExprId, path: &hir::QPath) -> bool {
        let ty = self.expr_ty(e);
        matches!(self.path_operand(e, path, ty), Some(Operand::Constant(c))
            if matches!(c.kind, ConstValue::Item(..) | ConstValue::Unevaluated(_)))
    }

    /// Whether `left / right` can't fail: only then it may be evaluated early.
    fn divides(&mut self, left: ExprId, right: ExprId) -> bool {
        let ty = self.norm(self.expr_ty(left));
        let all = super::expr::mask_of(ty, self.tcx.pointer_width);
        match self.known(right) {
            Known::Value(0) | Known::No => false,
            Known::Value(value) if ty.is_signed() && value & all == all => {
                let least = super::expr::int_min(ty, self.tcx.pointer_width);
                match self.known(left) {
                    Known::Value(value) => value & all != least,
                    Known::Constant => true,
                    Known::No => false,
                }
            }
            Known::Value(_) | Known::Constant => true,
        }
    }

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
            Adjust::Deref(None) => adjustments.get(i + 1).is_some_and(|next| {
                matches!(
                    next.kind,
                    Adjust::Borrow(Mutability::Not) | Adjust::RawBorrow(Mutability::Not)
                )
            }),
            Adjust::RawBorrow(Mutability::Not) => {
                i > 0 && matches!(adjustments[i - 1].kind, Adjust::Deref(None))
            }
            Adjust::Borrow(Mutability::Not)
            | Adjust::Unsize
            | Adjust::ReifyFnPointer
            | Adjust::ClosureFnPointer
            | Adjust::MutToConstPointer
            | Adjust::SafeToUnsafeFnPointer => true,
            _ => false,
        });
        builtin && self.is_constant_unadjusted(e)
    }

    fn is_constant_unadjusted(&mut self, e: ExprId) -> bool {
        let hir = self.hir;
        let overloaded = self.tr.overloaded.contains_key(&e);
        match &hir.expr(e).kind {
            ExprKind::Lit(_) | ExprKind::ConstBlock(_) | ExprKind::OffsetOf(..) => true,
            ExprKind::Closure(id) => self.captures_nothing(&self.tr, *id),
            ExprKind::Path(path) => {
                let ty = self.expr_ty(e);
                matches!(self.path_operand(e, path, ty), Some(Operand::Constant(c))
                    if matches!(c.kind,
                        ConstValue::Item(..) | ConstValue::Unevaluated(_) | ConstValue::ZeroSized))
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
            ExprKind::Block(block, _) => {
                (block.stmts.iter()).all(|statement| match statement.kind {
                    hir::StmtKind::Expr(e) => self.is_constant(e),
                    hir::StmtKind::Let { .. } => false,
                }) && block.tail.is_none_or(|tail| self.is_constant(tail))
            }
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
                let inside = match (self.known(*index), length) {
                    (Known::Value(index), Some(length)) => index < length as u128,
                    (Known::Constant, Some(length)) => length > 0,
                    _ => false,
                };
                inside && self.is_constant(*base) && !self.must_drop(*base)
            }
            ExprKind::Unary(hir::UnOp::Neg | hir::UnOp::Not, inner) if !overloaded => {
                self.is_constant(*inner)
            }
            ExprKind::Binary(op, left, right) if !overloaded => {
                // Whether two addresses are equal isn't known before linking.
                let left_ty = self.expr_ty(*left);
                if matches!(left_ty.kind(), TyKind::FnPtr(_) | TyKind::RawPtr(..)) {
                    return false;
                }
                let supported = match op {
                    BinOpKind::And | BinOpKind::Or => false,
                    BinOpKind::Div | BinOpKind::Rem => {
                        left_ty.is_float() || self.divides(*left, *right)
                    }
                    _ => true,
                };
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
                let checked = matches!(
                    BinOp::from_hir(*op),
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Shl | BinOp::Shr
                );
                checked && self.expr_ty(*left).is_integral()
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
            ExprKind::Block(block, _) => {
                (block.stmts.iter()).any(|statement| match statement.kind {
                    hir::StmtKind::Expr(e) => self.may_overflow(e),
                    hir::StmtKind::Let { .. } => false,
                }) || block.tail.is_some_and(|tail| self.may_overflow(tail))
            }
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

    fn captures_nothing(&self, tr: &TypeckResults, closure: hir::ClosureId) -> bool {
        (tr.closures[closure.index()].as_ref()).is_some_and(|closure| {
            closure.upvars.is_empty() && matches!(closure.ty.kind(), TyKind::Closure(..))
        })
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
        if !self.type_may_have(body.owner, ty, obstacle) {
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
            ExprKind::Closure(id) => !self.captures_nothing(tr, *id),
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
            ExprKind::Block(block, _) => block.tail.is_none_or(|tail| any(&[tail])),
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
                        let in_trait = hir
                            .parent(def)
                            .is_some_and(|parent| hir.def_kind(parent) == DefKind::Trait);
                        if in_trait {
                            return true;
                        }
                        let tr = self.tcx.typeck(*value);
                        let body = hir.body(*value);
                        tr.tainted_by_errors
                            || self.value_has(body, &tr, body.value, obstacle, depth + 1)
                                && self.computes(*value, obstacle, depth + 1)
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

    /// Whether what the body of a constant computes may contain the obstacle, going by which of
    /// its variables do where.
    fn computes(&self, constant: hir::BodyId, obstacle: Obstacle, depth: u32) -> bool {
        thread_local! {
            /// A constant can need itself, which is an error elsewhere.
            static COMPUTING: RefCell<Vec<hir::BodyId>> = const { RefCell::new(Vec::new()) };
        }
        if COMPUTING.with_borrow(|computing| computing.contains(&constant)) {
            return true;
        }
        let owner = self.tcx.hir.body(constant).owner;
        COMPUTING.with_borrow_mut(|computing| computing.push(constant));
        let mir = super::build(self.tcx, constant, false);
        COMPUTING.with_borrow_mut(|computing| computing.pop());
        let may = |ty: Ty| {
            let ty = crate::normalize_in(self.tcx, owner, ty);
            self.type_may_have(owner, ty, obstacle)
        };
        let read = |place: &Place, has: &[bool]| {
            let through = place.projection.contains(&PlaceElem::Deref);
            (through || has[place.local.index()]) && may(place_ty(self.tcx, &mir, place))
        };
        let operand = |operand: &Operand, has: &[bool]| match operand {
            Operand::Copy(place) | Operand::Move(place) => read(place, has),
            Operand::Constant(constant) => {
                may(constant.ty)
                    && match constant.kind {
                        ConstValue::Item(def, _) if depth <= 32 => {
                            match self.tcx.hir.get_item(def).map(|item| &item.kind) {
                                Some(hir::ItemKind::Const { body: Some(of), .. }) => {
                                    self.computes(*of, obstacle, depth + 1)
                                }
                                _ => true,
                            }
                        }
                        _ => true,
                    }
            }
        };
        let mut at_start: Vec<Option<Vec<bool>>> = vec![None; mir.blocks.len()];
        at_start[0] = Some(vec![false; mir.locals.len()]);
        let mut pending = vec![BasicBlock(0)];
        while let Some(block) = pending.pop() {
            let data = &mir.blocks[block.index()];
            let mut has = at_start[block.index()].clone().unwrap();
            for statement in &data.stmts {
                let StatementKind::Assign(to, value) = &statement.kind else {
                    continue;
                };
                let found = match value {
                    Rvalue::Use(from) | Rvalue::Repeat(from, _) | Rvalue::Cast(_, from, _) => {
                        operand(from, &has)
                    }
                    Rvalue::CopyForDeref(from) => read(from, &has),
                    Rvalue::Aggregate(_, parts) => {
                        self.type_itself_has(place_ty(self.tcx, &mir, to), obstacle)
                            || parts.iter().any(|part| operand(part, &has))
                    }
                    // What's borrowed can be changed.
                    Rvalue::Ref(Mutability::Mut, of) | Rvalue::RawPtr(_, of) => {
                        has[of.local.index()] |= may(mir.local_ty(of.local));
                        false
                    }
                    _ => may(place_ty(self.tcx, &mir, to)),
                };
                let holds = &mut has[to.local.index()];
                *holds = found || *holds && !to.is_local();
            }
            let Some(terminator) = &data.terminator else {
                continue;
            };
            match &terminator.kind {
                TerminatorKind::Return if has[Local::RETURN.index()] => return true,
                TerminatorKind::Call { destination, .. } => {
                    has[destination.local.index()] |= may(place_ty(self.tcx, &mir, destination));
                }
                _ => {}
            }
            for next in terminator.kind.successors() {
                let before = &mut at_start[next.index()];
                let known = before.is_some();
                let before = before.get_or_insert_with(|| vec![false; has.len()]);
                let mut changed = !known;
                for (before, &has) in before.iter_mut().zip(&has) {
                    changed |= has && !*before;
                    *before |= has;
                }
                if changed {
                    pending.push(next);
                }
            }
        }
        false
    }

    fn type_may_have(&self, owner: hir::DefId, ty: Ty, obstacle: Obstacle) -> bool {
        if obstacle == Obstacle::NeedsDrop {
            return crate::layout::LayoutCx::new(self.tcx).needs_drop(ty);
        }
        let Some(freeze) = self.tcx.lang_item("freeze") else {
            return true;
        };
        let infcx = urc_ty::infer::InferCtxt::new(self.tcx);
        let env = urc_ty::traits::ParamEnv::for_item(self.tcx, owner);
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

fn place_ty(tcx: &TyCtxt<'_>, mir: &Body, place: &Place) -> Ty {
    (place.projection.iter()).fold(mir.local_ty(place.local), |ty, element| {
        crate::mono::projection_ty(tcx, ty, element)
    })
}
