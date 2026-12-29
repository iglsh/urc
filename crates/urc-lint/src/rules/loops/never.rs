//! Loops that never run a second time.

use super::{is_todo, iterator_text};
use crate::cx::{BodyCx, ForLoop};
use crate::diag::{Applicability, Finding};
use crate::lint::*;
use crate::tree::{self, SpanExt};
use urc_hir::*;

#[derive(Clone, Copy, PartialEq)]
enum Flow {
    /// It may get to `continue` of the loop.
    Again,
    /// It leaves for sure.
    Leaves,
    Goes,
}

struct Never<'b, 'a> {
    cx: &'b BodyCx<'a>,
    main: LoopId,
    /// Blocks that a `break` inside of them goes to the end of.
    left: Vec<LoopId>,
    /// Whether something that isn't a jump is why it leaves.
    by_type: bool,
}

pub fn check(cx: &BodyCx<'_>, e: ExprId, main: LoopId, found: Option<&ForLoop>) {
    if !cx.wants(NEVER_LOOP) || cx.is_macro(e) || !cx.text(e).ends_with('}') || cx.text(e) == "}" {
        return;
    }
    let mut never = Never {
        cx,
        main,
        left: Vec::new(),
        by_type: false,
    };
    let flow = match (found, cx.kind(e)) {
        (Some(found), _) => never.expr(found.body),
        (None, ExprKind::Loop { body, .. }) => never.block(body),
        _ => return,
    };
    if flow != Flow::Leaves {
        return;
    }
    let span = cx.span(e);
    let mut finding = Finding::new(NEVER_LOOP, span, "this loop never actually loops");
    if let Some(found) = found {
        let head = span.with_hi(cx.span(found.iter).hi);
        let jumps = tree::any_here(cx.body, found.body, &mut |e| {
            matches!(
                cx.kind(e),
                ExprKind::Break { .. } | ExprKind::Continue { .. }
            )
        });
        let is_labelled = cx.body.loops[main.index()].label.is_some();
        let how = match jumps || is_labelled {
            _ if never.by_type => Applicability::Placeholders,
            true => Applicability::Unspecified,
            false => Applicability::Exact,
        };
        let text = format!(
            "if let Some({}) = {}.next()",
            cx.snippet(cx.pat_span(found.pat)),
            iterator_text(cx, found.iter, span)
        );
        finding = finding.suggest(
            "if you need the first element of the iterator, try writing",
            head,
            text,
            how,
        );
    }
    cx.lint(e, finding);
}

pub fn adapter(cx: &BodyCx<'_>, e: ExprId, iter: ExprId, body: ExprId) {
    if !cx.ty(body).is_never()
        || tree::any_here(cx.body, body, &mut |e| {
            matches!(cx.kind(e), ExprKind::Return(_))
        })
    {
        return;
    }
    let span = cx.span(e);
    let text = format!(
        "if let Some(x) = {}.next() {{ ... }}",
        cx.text_in(iter, span)
    );
    let finding = Finding::new(
        NEVER_LOOP,
        span,
        "this iterator reduction never loops (closure always diverges)",
    )
    .note("if you only need one element, `if let Some(x) = iter.next()` is clearer")
    .suggest(
        "consider this pattern",
        span,
        text,
        Applicability::Placeholders,
    );
    cx.lint(e, finding);
}

fn either(a: Flow, b: Flow) -> Flow {
    match (a, b) {
        (Flow::Again, _) | (_, Flow::Again) => Flow::Again,
        (Flow::Goes, _) | (_, Flow::Goes) => Flow::Goes,
        _ => Flow::Leaves,
    }
}

impl Never<'_, '_> {
    fn all(&mut self, es: impl IntoIterator<Item = ExprId>) -> Flow {
        es.into_iter()
            .map(|e| self.expr(e))
            .find(|flow| *flow != Flow::Goes)
            .unwrap_or(Flow::Goes)
    }

    fn block(&mut self, block: &Block) -> Flow {
        for stmt in &block.stmts {
            let flow = match &stmt.kind {
                StmtKind::Expr(e) => self.expr(*e),
                StmtKind::Let {
                    init: Some(init),
                    els,
                    ..
                } => match (self.expr(*init), els) {
                    (Flow::Goes, Some(els)) => match self.block(els) {
                        Flow::Again => Flow::Again,
                        _ => Flow::Goes,
                    },
                    (flow, _) => flow,
                },
                StmtKind::Let { .. } => Flow::Goes,
            };
            if flow != Flow::Goes {
                return flow;
            }
        }
        block.tail.map_or(Flow::Goes, |tail| self.expr(tail))
    }

    fn expr(&mut self, e: ExprId) -> Flow {
        let cx = self.cx;
        let flow = match cx.kind(e) {
            ExprKind::Binary(BinOpKind::And | BinOpKind::Or, a, _) => self.expr(*a),
            ExprKind::Loop { body, .. } => match self.block(body) {
                Flow::Again => Flow::Again,
                _ => Flow::Goes,
            },
            ExprKind::If { cond, then, els } => match self.expr(*cond) {
                Flow::Goes => {
                    let then = self.expr(*then);
                    let els = els.map_or(Flow::Goes, |els| self.expr(els));
                    either(then, els)
                }
                flow => flow,
            },
            ExprKind::Match {
                scrutinee, arms, ..
            } => match self.expr(*scrutinee) {
                Flow::Goes => arms
                    .iter()
                    .fold(Flow::Leaves, |flow, arm| either(flow, self.expr(arm.body))),
                flow => flow,
            },
            ExprKind::Block(block, label) => {
                let flow = self.block(block);
                match label {
                    Some(label) if flow == Flow::Leaves && self.left.contains(label) => Flow::Goes,
                    _ => flow,
                }
            }
            ExprKind::Continue { target, .. } => match *target == Some(self.main) {
                true => Flow::Again,
                false => Flow::Leaves,
            },
            ExprKind::Break { target, value } => match self.all(*value) {
                Flow::Goes => {
                    self.left.extend(*target);
                    Flow::Leaves
                }
                flow => flow,
            },
            ExprKind::Return(value) => match self.all(*value) {
                Flow::Goes => Flow::Leaves,
                flow => flow,
            },
            ExprKind::Closure(_) | ExprKind::Yield(_) | ExprKind::ConstBlock(_) | ExprKind::Err => {
                Flow::Goes
            }
            ExprKind::InlineAsm(_) => return Flow::Again,
            _ => {
                let mut inside = Vec::new();
                tree::children(cx.body, e, &mut |child, _| inside.push(child));
                self.all(inside)
            }
        };
        let flow = match flow {
            Flow::Goes
                if cx.ty(e).is_never() && !matches!(cx.kind(e), ExprKind::Block(_, Some(_))) =>
            {
                self.by_type = true;
                Flow::Leaves
            }
            flow => flow,
        };
        if flow == Flow::Leaves && is_todo(cx, e) {
            Flow::Again
        } else {
            flow
        }
    }
}
