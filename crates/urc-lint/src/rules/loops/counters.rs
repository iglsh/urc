//! Variables that count what a loop does.

use super::{enclosing_loop, is_declared_in, iterator_text, label, mutation, uses_around};
use crate::cx::{BodyCx, ForLoop, Prec};
use crate::diag::{Applicability, Finding};
use crate::lint::*;
use crate::tree::{self, SpanExt};
use urc_hir::*;
use urc_ty::TyKind as Kind;

/// A variable that starts somewhere before a loop and goes up by one at the end of its body.
pub struct Counter {
    pub local: LocalId,
    pub start: ExprId,
}

pub fn counters(cx: &BodyCx<'_>, e: ExprId, found: &ForLoop) -> Vec<Counter> {
    let ExprKind::Block(block, _) = cx.kind(found.body) else {
        return Vec::new();
    };
    let mut counters = Vec::new();
    let ends = block.stmts.iter().map(|stmt| match stmt.kind {
        StmtKind::Expr(step) => Some(step),
        _ => None,
    });
    for (at, step) in ends.chain([block.tail]).enumerate() {
        let Some(step) = step else { continue };
        let ExprKind::AssignOp(BinOpKind::Add, to, by) = cx.kind(step) else {
            continue;
        };
        let Some(local) = cx.local(*to) else { continue };
        if !cx.is_lit(*by, 1) || !matches!(cx.ty(*to).kind(), Kind::Int(_) | Kind::Uint(_)) {
            continue;
        }
        let part = |stmt: &Stmt| -> Vec<ExprId> {
            match &stmt.kind {
                StmtKind::Expr(e) => vec![*e],
                StmtKind::Let { init, els, .. } => {
                    let els = els.iter().flat_map(|els| {
                        els.stmts
                            .iter()
                            .filter_map(|stmt| match stmt.kind {
                                StmtKind::Expr(e) => Some(e),
                                _ => None,
                            })
                            .chain(els.tail)
                    });
                    init.iter().copied().chain(els).collect()
                }
            }
        };
        let before: Vec<ExprId> = block.stmts[..at].iter().flat_map(part).collect();
        let after: Vec<ExprId> = block
            .stmts
            .iter()
            .skip(at + 1)
            .flat_map(part)
            .chain(block.tail.filter(|&tail| tail != step))
            .collect();
        let skips = |e: ExprId| {
            tree::any_here(cx.body, e, &mut |e| {
                matches!(cx.kind(e), ExprKind::Continue { .. })
            })
        };
        if after.iter().any(|&e| cx.uses(e, local))
            || before
                .iter()
                .any(|&e| mutation(cx, e, local).is_some() || skips(e))
        {
            continue;
        }
        if let Some(start) = start(cx, e, local) {
            counters.push(Counter { local, start });
        }
    }
    counters
}

/// What a variable is set to before a loop that's the only one to use it.
fn start(cx: &BodyCx<'_>, e: ExprId, local: LocalId) -> Option<ExprId> {
    let block = cx.around(e).find_map(|e| match cx.kind(e) {
        ExprKind::Block(block, _) | ExprKind::Loop { body: block, .. } => Some(block),
        _ => None,
    })?;
    let pat = cx.body.local(local).pat;
    let mut start = None;
    let mut set = None;
    for stmt in &block.stmts {
        match &stmt.kind {
            StmtKind::Let {
                pat: made, init, ..
            } if *made == pat => start = *init,
            StmtKind::Expr(found) if *found == e => break,
            StmtKind::Expr(found) => {
                if let ExprKind::Assign(to, value) = cx.kind(*found)
                    && cx.local(*to) == Some(local)
                {
                    (start, set) = (Some(*value), Some(*to));
                }
            }
            _ => {}
        }
    }
    let start = start?;
    let (before, after) = uses_around(cx, e, local);
    let is_again = enclosing_loop(cx, e).is_some_and(|outer| !is_declared_in(cx, local, outer));
    let is_last = match set {
        Some(set) => before.last() == Some(&set),
        None => before.is_empty(),
    };
    (is_last && after.is_empty() && (!is_again || set.is_some() && before.len() == 1))
        .then_some(start)
}

pub fn check(cx: &BodyCx<'_>, e: ExprId, found: &ForLoop) {
    if !cx.wants(EXPLICIT_COUNTER_LOOP) {
        return;
    }
    for Counter { local, start } in counters(cx, e, found) {
        let name = cx.body.local(local).name.as_str();
        let outer = cx.span(e);
        let span = outer.with_hi(cx.span(found.iter).hi);
        let label = label(cx, found.id);
        let pat = cx.snippet(cx.pat_span(found.pat));
        let iter = iterator_text(cx, found.iter, outer);
        let ty = cx.ty(start);
        let is_usize = ty.to_string() == "usize";
        let is_zero = cx.is_lit(start, 0);
        let message = format!("the variable `{name}` is used as a loop counter");
        let finding = Finding::new(EXPLICIT_COUNTER_LOOP, span, message);
        let is_untyped = matches!(cx.lit(start), Some(lit) if lit.suffix.as_str().is_empty());
        let from = match is_untyped && !is_usize {
            true => format!("{}_{ty}", cx.text_in(start, outer)),
            false => cx.text_at(start, Prec::Or, outer),
        };
        let finding = match cx.range(found.iter) {
            _ if is_zero && is_usize => finding.suggest(
                "consider using",
                span,
                format!("{label}for ({name}, {pat}) in {iter}.enumerate()"),
                Applicability::Maybe,
            ),
            Some(range)
                if pat == "_"
                    && !range.closed
                    && range.start.is_some_and(|start| cx.is_lit(start, 0))
                    && range.end.is_some() =>
            {
                let end = cx.text_in(range.end.unwrap(), outer);
                finding.suggest(
                    "consider using",
                    span,
                    format!("{label}for {name} in ({from}..).take({end})"),
                    Applicability::Maybe,
                )
            }
            _ => finding.suggest(
                "consider using",
                span,
                format!("{label}for ({name}, {pat}) in ({from}..).zip({iter})"),
                Applicability::Maybe,
            ),
        };
        let finding = match is_zero && !is_usize {
            true => finding.note(format!(
                "`{name}` is of type `{ty}`, making it ineligible for `Iterator::enumerate`"
            )),
            false => finding,
        };
        cx.lint(e, finding);
    }
}
