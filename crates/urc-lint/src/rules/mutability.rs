//! `mut` on variables that don't change.

use crate::cx::BodyCx;
use crate::diag::{Applicability, Finding};
use crate::lint::*;
use crate::tree::{Role, SpanExt};
use urc_hir::{ExprId, ExprKind, LocalId, Mutability, PatId, PatKind, UnOp};
use urc_span::FxHashSet;
use urc_ty::typeck::Adjust;
use urc_ty::{Ty, TyKind as Kind};

pub fn check(cx: &BodyCx<'_>) {
    if !cx.wants(UNUSED_MUT) || !cx.body.locals.iter().any(|local| local.mutable) {
        return;
    }
    if cx
        .body
        .exprs
        .iter()
        .any(|e| matches!(e.kind, ExprKind::Err | ExprKind::InlineAsm(_)))
    {
        return;
    }
    let mut changed: FxHashSet<LocalId> = FxHashSet::default();
    let mut assigned: FxHashSet<LocalId> = FxHashSet::default();
    for index in 0..cx.body.exprs.len() {
        let e = ExprId(index as u32);
        let Some(local) = cx.local(e) else { continue };
        if !cx.body.local(local).mutable || changed.contains(&local) {
            continue;
        }
        match change(cx, e) {
            Change::None => {}
            // The first value of a variable declared without one.
            Change::Assign
                if is_late(cx, local) && !may_repeat(cx, e, local) && assigned.insert(local) => {}
            _ => {
                changed.insert(local);
            }
        }
    }
    for (index, local) in cx.body.locals.iter().enumerate() {
        if !local.mutable || changed.contains(&LocalId(index as u32)) {
            continue;
        }
        let mut edits = Vec::new();
        for pat in &cx.body.pats {
            if !matches!(&pat.kind, PatKind::Binding { local, .. } if local.index() == index) {
                continue;
            }
            // The pattern of `mut self` is just `self`.
            let before = cx.snippet(
                pat.span
                    .with_lo(pat.span.lo.saturating_sub(10))
                    .with_hi(pat.span.lo),
            );
            let text = cx.snippet(pat.span);
            if let Some(rest) = text.strip_prefix("mut") {
                let len = text.len() - rest.trim_start().len();
                edits.push((pat.span.with_hi(pat.span.lo + len as u32), String::new()));
            } else if local.name.as_str() == "self" && before.ends_with("mut ") {
                edits.push((
                    pat.span.with_lo(pat.span.lo - 4).with_hi(pat.span.lo),
                    String::new(),
                ));
            }
        }
        // `ref mut` is another thing, and so is what a macro makes up.
        if edits.is_empty() || local.name.as_str().starts_with('_') {
            continue;
        }
        let finding = Finding::new(
            UNUSED_MUT,
            edits[0].0.with_hi(local.name.span.hi),
            "variable does not need to be mutable",
        );
        let is_plain = !local.name.span.from_expansion();
        let finding = if is_plain {
            finding.suggest_all("remove this `mut`", edits, Applicability::Exact)
        } else {
            finding
        };
        cx.lint_pat(local.pat, finding);
    }
}

fn is_late(cx: &BodyCx<'_>, local: LocalId) -> bool {
    matches!(cx.let_with(cx.body.local(local).pat), Some((None, _)))
}

/// Whether an assignment can be run more than once for a variable.
fn may_repeat(cx: &BodyCx<'_>, e: ExprId, local: LocalId) -> bool {
    let place = cx.pat_span(cx.body.local(local).pat);
    cx.around(e).any(|at| {
        let span = cx.span(at);
        let is_loop = matches!(cx.kind(at), ExprKind::Loop { .. } | ExprKind::Closure(_));
        is_loop && !(span.lo <= place.lo && place.hi <= span.hi)
    })
}

enum Change {
    None,
    Assign,
    Other,
}

/// What a mention of a variable does to it.
fn change(cx: &BodyCx<'_>, e: ExprId) -> Change {
    let mut at = e;
    // Behind `Deref` and `Index`, which are `DerefMut` and `IndexMut` if the place they give is changed.
    let mut is_behind = false;
    let is_changeable = |ty: Ty| matches!(ty.kind(), Kind::Ref(_, Mutability::Mut));
    loop {
        let mut ty = cx.ty(at);
        let is_operand = |parent: ExprId| {
            matches!(
                cx.kind(parent),
                ExprKind::Index(..) | ExprKind::Unary(UnOp::Deref, _)
            ) && cx.types.overloaded.contains_key(&parent)
        };
        let is_operand = cx.parent(at).is_some_and(is_operand) && cx.role(at) != Role::Right;
        for step in cx.types.adjustments.get(&at).into_iter().flatten() {
            match step.kind {
                Adjust::Deref(None) if cx.is(ty, "Box") || is_behind && is_changeable(ty) => {}
                Adjust::Deref(None) => return Change::None,
                Adjust::Deref(Some(deref)) if deref.mutbl == Mutability::Mut => {
                    return Change::Other;
                }
                Adjust::Deref(Some(_)) => is_behind = true,
                Adjust::Borrow(Mutability::Mut) | Adjust::RawBorrow(Mutability::Mut) => {
                    return Change::Other;
                }
                Adjust::Borrow(_) if is_operand => {}
                Adjust::Borrow(_) | Adjust::RawBorrow(_) => return Change::None,
                _ => return Change::None,
            }
            ty = step.target;
        }
        let Some(parent) = cx.parent(at) else {
            return Change::None;
        };
        match (cx.kind(parent), cx.role(at)) {
            (ExprKind::Field(..), _) => at = parent,
            (ExprKind::Index(..) | ExprKind::Unary(UnOp::Deref, _), _) if is_operand => {
                is_behind = true;
                at = parent;
            }
            (ExprKind::Index(..), Role::Receiver) => at = parent,
            (ExprKind::Unary(UnOp::Deref, _), _)
                if cx.is(ty, "Box") || is_behind && is_changeable(ty) =>
            {
                at = parent
            }
            (ExprKind::Unary(UnOp::Deref, _), _) => return Change::None,
            (ExprKind::Assign(..), Role::Left) if at == e => return Change::Assign,
            (ExprKind::Assign(..) | ExprKind::AssignOp(..), Role::Left) => return Change::Other,
            (ExprKind::AddrOf(_, Mutability::Mut, _), _) => return Change::Other,
            // `f()` for a closure that changes something.
            (ExprKind::Call(..), Role::Callee) => {
                let is_changing = match *ty.kind() {
                    Kind::FnDef(..) | Kind::FnPtr(_) | Kind::Ref(..) => false,
                    _ => {
                        let callee = cx.types.overloaded.get(&parent);
                        callee.is_none_or(|callee| cx.hir.name(callee.def).as_str() == "call_mut")
                    }
                };
                return if is_changing {
                    Change::Other
                } else {
                    Change::None
                };
            }
            (ExprKind::Match { arms, .. }, Role::Scrutinee) => {
                return borrowed(cx, arms.iter().map(|arm| arm.pat));
            }
            (ExprKind::Let { pat, .. }, Role::LetInit) => return borrowed(cx, [*pat].into_iter()),
            (_, Role::Init) => {
                let pat = cx.let_of(at).map(|(pat, _)| pat);
                return pat.map_or(Change::Other, |pat| borrowed(cx, [pat].into_iter()));
            }
            _ => return Change::None,
        }
    }
}

fn borrowed(cx: &BodyCx<'_>, mut pats: impl Iterator<Item = PatId>) -> Change {
    match pats.any(|pat| cx.types.pat_has_ref_mut(cx.body, pat)) {
        true => Change::Other,
        false => Change::None,
    }
}
