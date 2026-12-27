//! `return`s and bindings right before the end. After clippy's `returns`.

use crate::cx::BodyCx;
use crate::diag::{Applicability, Finding};
use crate::lint::{LET_AND_RETURN, NEEDLESS_RETURN};
use urc_hir::*;
use urc_span::Span;

pub fn body(cx: &BodyCx<'_>) {
    if cx.body.kind == BodyKind::Fn {
        last(cx, cx.body.value, None);
    }
}

pub fn closure(cx: &BodyCx<'_>, closure: &ClosureData) {
    if closure.kind == ClosureKind::Closure {
        last(cx, closure.body, None);
    }
}

/// Looks for `return`s in what's run last. `semi` is a statement's span with its semicolon.
fn last(cx: &BodyCx<'_>, e: ExprId, semi: Option<Span>) {
    if cx.is_made_up(e) {
        return;
    }
    match cx.kind(e) {
        ExprKind::Return(value) => needless_return(cx, e, *value, semi),
        ExprKind::Block(block, None) => match (block.tail, block.stmts.last()) {
            (Some(tail), _) => last(cx, tail, None),
            (None, Some(stmt)) => {
                if let StmtKind::Expr(e) = stmt.kind {
                    last(cx, e, Some(stmt.span));
                }
            }
            _ => {}
        },
        ExprKind::If { then, els, .. } if els.is_some() || semi.is_none() => {
            last(cx, *then, None);
            if let Some(els) = els {
                last(cx, *els, None);
            }
        }
        ExprKind::Match {
            arms,
            source: MatchSource::Normal,
            ..
        } => arms.iter().for_each(|arm| last(cx, arm.body, None)),
        _ => {}
    }
}

fn needless_return(cx: &BodyCx<'_>, e: ExprId, value: Option<ExprId>, semi: Option<Span>) {
    let span = cx.span(e);
    if span.from_expansion() {
        return;
    }
    let whole = match semi {
        Some(stmt) if stmt.ctxt == span.ctxt => stmt,
        _ => span,
    };
    let finding = Finding::new(NEEDLESS_RETURN, span, "unneeded `return` statement");
    let finding = match value {
        Some(value) => {
            let text = cx.text_in(value, span).to_owned();
            // `return if … {} else {};` as a statement would end after the `if`'s value; as
            // the last expression it's fine.
            finding.suggest("remove `return`", whole, text, Applicability::Exact)
        }
        None => {
            let is_arm = cx.role(e) == crate::tree::Role::Arm;
            let (message, text) = match is_arm {
                true => ("replace `return` with a unit value", "()"),
                false => ("remove `return`", ""),
            };
            finding.suggest(message, whole, text, Applicability::Exact)
        }
    };
    cx.lint(e, finding);
}

/// `let x = …; x`
pub fn block(cx: &BodyCx<'_>, e: ExprId, block: &Block) {
    let Some(tail) = block.tail else { return };
    let Some(Stmt {
        kind:
            StmtKind::Let {
                pat,
                ty: None,
                init: Some(init),
                els: None,
                super_: false,
            },
        span,
        ..
    }) = block.stmts.last()
    else {
        return;
    };
    let returned = cx.peel_blocks(tail);
    let is_same = cx.pat_local(*pat).is_some_and(|local| cx.local(returned) == Some(local));
    let ctxt = block.span.ctxt;
    if !is_same
        || [cx.span(tail).ctxt, span.ctxt, cx.span(*init).ctxt] != [ctxt; 3]
        || cx.has_comment(span.to(cx.span(tail)))
        || cx.inputs.attributes_in(*span)
        || borrows_from_block(cx, *init)
    {
        return;
    }
    let mut text = cx.text(*init).to_owned();
    if cx.is_adjusted(tail) {
        text += " as _";
    }
    let finding = Finding::new(
        LET_AND_RETURN,
        cx.span(tail),
        "returning the result of a `let` binding from a block",
    )
    .also(*span, "unnecessary `let` binding")
    .suggest_all(
        "return the expression directly",
        vec![(*span, String::new()), (cx.span(tail), text)],
        Applicability::Exact,
    );
    cx.lint(e, finding);
}

/// Whether a temporary in it may borrow from a local, which it would outlive as the last
/// expression of a block before the 2024 edition.
fn borrows_from_block(cx: &BodyCx<'_>, init: ExprId) -> bool {
    crate::tree::any(cx.body, init, &mut |e| {
        let is_call = matches!(cx.kind(e), ExprKind::Call(..) | ExprKind::MethodCall { .. });
        is_call && cx.needs_drop(cx.ty(e)) && cx.may_borrow(cx.ty(e))
    })
}
