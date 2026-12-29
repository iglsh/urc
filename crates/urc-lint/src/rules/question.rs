//! What `?` or `let … else` would do. After clippy's `question_mark` and `manual_let_else`.

use crate::cx::{BodyCx, Prec};
use crate::diag::{Applicability, Finding};
use crate::lint::*;
use urc_hir::*;

fn applies(cx: &BodyCx<'_>, e: ExprId) -> bool {
    cx.wants(QUESTION_MARK)
        && cx.msrv(1, 13)
        && !cx.is_on(e, QUESTION_MARK_USED)
        && !cx.span(e).from_expansion()
        && !cx.in_const(e)
        && !in_try_block(cx, e)
}

/// Whether `?` there would leave a `try` block or a coroutine instead of the function.
/// `x?`, where it's not wanted
pub fn used(cx: &BodyCx<'_>, e: ExprId) {
    if cx.wants(QUESTION_MARK_USED) && cx.tried(e).is_some() && !cx.span(e).from_expansion() {
        let finding = Finding::new(QUESTION_MARK_USED, cx.span(e), "the `?` operator was used");
        cx.lint(
            e,
            finding.help("consider using a custom macro or match expression"),
        );
    }
}

fn in_try_block(cx: &BodyCx<'_>, e: ExprId) -> bool {
    cx.around(e).any(|e| match cx.kind(e) {
        ExprKind::Block(block, _) => block.tail.is_some_and(|tail| match cx.kind(tail) {
            ExprKind::Call(f, _) => {
                matches!(cx.kind(*f), ExprKind::Path(QPath::LangItem(name, _)) if name.as_str() == "from_output")
            }
            _ => false,
        }),
        _ => false,
    })
}

/// The value of a `return` that's all there is in a block.
fn returned(cx: &BodyCx<'_>, e: ExprId) -> Option<ExprId> {
    match cx.kind(cx.peel_stmt_block(e)) {
        ExprKind::Return(value) => *value,
        _ => None,
    }
}

/// Whether what's returned is the failure that `source` has: `None`, or `Err(e)`.
fn is_failure(cx: &BodyCx<'_>, value: ExprId, source: ExprId, error: Option<LocalId>) -> bool {
    let value = cx.peel_blocks(value);
    match cx.std_ty(cx.ty(source)) {
        Some("Option") => cx.is_none(value) && !cx.span(value).from_expansion(),
        Some("Result") => match error {
            Some(error) => match cx.wrapped(value) {
                Some(("Err", inner)) => cx.local(inner) == Some(error) && !cx.is_adjusted(inner),
                _ => false,
            },
            None => cx.local(value).is_some() && cx.local(value) == cx.local(source),
        },
        _ => false,
    }
}

/// `if x.is_none() { return None; }`
pub fn if_return(cx: &BodyCx<'_>, e: ExprId, cond: ExprId, then: ExprId) {
    if !applies(cx, e) || super::ifs::is_else(cx, e) {
        return;
    }
    if let ExprKind::Let { pat, init } = cx.kind(cond) {
        return if_err(cx, e, *pat, *init, then);
    }
    let Some(m) = cx.method(cond) else { return };
    let wanted = match cx.std_call(cond) {
        Some("Option::is_none") => "Option",
        Some("Result::is_err") => "Result",
        _ => return,
    };
    if !cx.is(cx.ty(m.receiver), wanted) {
        return;
    }
    let Some(value) = returned(cx, then) else {
        return;
    };
    if !is_failure(cx, value, m.receiver, None) {
        return;
    }
    let span = cx.span(e);
    let is_place = !matches!(
        cx.kind(m.receiver),
        ExprKind::Call(..) | ExprKind::MethodCall { .. }
    );
    let by_ref = if is_place && !cx.is_copy(cx.ty(m.receiver)) {
        ".as_ref()"
    } else {
        ""
    };
    let text = format!("{}{by_ref}?;", cx.text_in(m.receiver, span));
    let message = "this block may be rewritten with the `?` operator";
    cx.replace(QUESTION_MARK, e, message, "replace it with", text);
}

/// `if let Err(e) = x { return Err(e); }`
fn if_err(cx: &BodyCx<'_>, e: ExprId, pat: PatId, init: ExprId, then: ExprId) {
    let Some(("Err", inner)) = cx.wrapped_pat(pat) else {
        return;
    };
    let Some((error, mode)) = cx.binding(inner) else {
        return;
    };
    let Some(value) = returned(cx, then) else {
        return;
    };
    if !cx.is(cx.ty(init), "Result") || !is_failure(cx, value, init, Some(error)) {
        return;
    }
    if is_used_later(cx, e, init) {
        return;
    }
    let method = by_ref(mode);
    let text = format!("{}{method}?;", cx.text_at(init, Prec::Postfix, cx.span(e)));
    let message = "this block may be rewritten with the `?` operator";
    cx.replace(QUESTION_MARK, e, message, "replace it with", text);
}

fn by_ref(mode: BindingMode) -> &'static str {
    match mode {
        BindingMode::Ref { mutable: true } => ".as_mut()",
        BindingMode::Ref { mutable: false } => ".as_ref()",
        BindingMode::Value { .. } => "",
    }
}

/// Whether a local that `?` would move is used after `e`.
pub fn is_used_later(cx: &BodyCx<'_>, e: ExprId, init: ExprId) -> bool {
    let Some(local) = cx.local(init) else {
        return false;
    };
    if cx.is_copy(cx.ty(init)) {
        return false;
    }
    let end = cx.span(e).hi;
    let in_loop = cx
        .around(e)
        .any(|e| matches!(cx.kind(e), ExprKind::Loop { .. }));
    in_loop
        || (0..cx.body.exprs.len())
            .map(|i| ExprId(i as u32))
            .any(|other| cx.span(other).lo >= end && cx.local(other) == Some(local))
}

/// `if let Some(x) = y { x } else { return None }`
pub fn if_let_else(cx: &BodyCx<'_>, e: ExprId, cond: ExprId, then: ExprId, els: ExprId) {
    let ExprKind::Let { pat, init } = cx.kind(cond) else {
        return;
    };
    if !applies(cx, e) {
        return;
    }
    let Some((name, inner)) = cx.wrapped_pat(*pat) else {
        return;
    };
    let wanted = match name {
        "Some" => "Option",
        "Ok" => "Result",
        _ => return,
    };
    let Some((local, mode)) = cx.binding(inner) else {
        return;
    };
    let Some(value) = returned(cx, els) else {
        return;
    };
    // The error of a `Result` isn't there in `else`.
    if wanted != "Option"
        || !cx.is(cx.ty(*init), wanted)
        || !is_failure(cx, value, *init, None)
        || is_used_later(cx, e, *init)
        || super::ifs::has_cfg(cx, e)
    {
        return;
    }
    let span = cx.span(e);
    let message = "this block may be rewritten with the `?` operator";
    let finding = Finding::new(QUESTION_MARK, span, message);
    let is_same = cx.local(cx.peel_blocks(then)) == Some(local);
    if !is_same {
        cx.lint(e, finding);
        return;
    }
    let is_stmt = cx.ty(e).is_unit() || matches!(cx.role(e), crate::tree::Role::Stmt { .. });
    let semi = if is_stmt { ";" } else { "" };
    let mut text = format!(
        "{}{}?{semi}",
        cx.text_at(*init, Prec::Postfix, span),
        by_ref(mode)
    );
    if super::ifs::is_else(cx, e) {
        text = format!("{{ {text} }}");
    }
    cx.lint(
        e,
        finding.suggest("replace it with", span, text, Applicability::Exact),
    );
}

/// `match x { Some(x) => x, None => return None }`
pub fn match_(cx: &BodyCx<'_>, e: ExprId, scrutinee: ExprId, arms: &[Arm]) {
    let [first, second] = arms else { return };
    if first.guard.is_some() || second.guard.is_some() || !applies(cx, e) {
        return;
    }
    // What a closure returns may only be known by the `Err(…)`.
    let in_closure = cx
        .around(e)
        .any(|e| matches!(cx.kind(e), ExprKind::Closure(_)));
    if in_closure || super::ifs::has_cfg(cx, e) {
        return;
    }
    let ty = cx.peel_refs(cx.ty_adjusted(scrutinee));
    let is_option = match cx.std_ty(ty) {
        Some("Option") => true,
        Some("Result") => false,
        _ => return,
    };
    let fails = |arm: &Arm| -> bool {
        let ExprKind::Return(Some(value)) = cx.kind(cx.peel_blocks(arm.body)) else {
            return false;
        };
        if is_option {
            return cx.unit_pat(arm.pat) == Some("None")
                && cx.is_none(*value)
                && !cx.span(*value).from_expansion();
        }
        let Some(("Err", pat)) = cx.wrapped_pat(arm.pat) else {
            return false;
        };
        let Some(("Err", inner)) = cx.wrapped(*value) else {
            return false;
        };
        let inner = match cx.std_call(inner) {
            Some("Into::into") => match cx.kind(inner) {
                ExprKind::MethodCall { receiver, .. } => *receiver,
                ExprKind::Call(_, args) => args[0],
                _ => inner,
            },
            _ if cx.is_adjusted(inner) => return false,
            _ => inner,
        };
        cx.pat_local(pat).is_some() && cx.local(inner) == cx.pat_local(pat)
    };
    let happy = match (fails(first), fails(second)) {
        (true, false) => second,
        (false, true) => first,
        _ => return,
    };
    let Some((name, pat)) = cx.wrapped_pat(happy.pat) else {
        return;
    };
    let Some((local, mode)) = cx.binding(pat) else {
        return;
    };
    if name != if is_option { "Some" } else { "Ok" } {
        return;
    }
    let span = cx.span(e);
    let finding = Finding::new(
        QUESTION_MARK,
        span,
        "this `match` expression can be replaced with `?`",
    );
    if cx.local(cx.peel_blocks(happy.body)) != Some(local) {
        // The value is named and worked with.
        cx.lint(e, finding);
        return;
    }
    let by_ref = match (by_ref(mode), cx.kind(scrutinee)) {
        ("", ExprKind::AddrOf(BorrowKind::Ref, Mutability::Mut, _)) => ".as_mut()",
        ("", ExprKind::AddrOf(BorrowKind::Ref, Mutability::Not, _)) => ".as_ref()",
        (method, _) => method,
    };
    let base = match by_ref {
        "" => scrutinee,
        _ => cx.peel_refs_of(scrutinee),
    };
    let text = format!("{}{by_ref}?", cx.text_at(base, Prec::Postfix, span));
    cx.lint(
        e,
        finding.suggest("try instead", span, text, Applicability::Exact),
    );
}

/// `let Some(x) = y else { return None };`
pub fn let_else(cx: &BodyCx<'_>, stmt: &Stmt) {
    let StmtKind::Let {
        pat,
        init: Some(init),
        els,
        ty,
        ..
    } = &stmt.kind
    else {
        return;
    };
    if stmt.span.from_expansion() {
        return;
    }
    let Some(els) = els else {
        if ty.is_none() {
            manual_let_else(cx, stmt, *pat, *init);
        }
        return;
    };
    if !applies(cx, *init) {
        return;
    }
    let Some(("Some", inner)) = cx.wrapped_pat(*pat) else {
        return;
    };
    let value = match (els.stmts.as_slice(), els.tail) {
        ([], Some(e)) => returned(cx, e),
        (
            [
                Stmt {
                    kind: StmtKind::Expr(e),
                    ..
                },
            ],
            None,
        ) => returned(cx, *e),
        _ => None,
    };
    let Some(value) = value else { return };
    let has_mode = !matches!(
        cx.pat(inner),
        PatKind::Binding {
            mode: BindingMode::Value { .. },
            sub: None,
            ..
        }
    );
    if !cx.is(cx.ty_adjusted(*init), "Option")
        || cx.is_refutable(inner)
        || !is_failure(cx, value, *init, None)
        || cx.has_comment(els.span)
        || cx.snippet(els.span).contains("cfg")
    {
        return;
    }
    let message = "this `let...else` may be rewritten with the `?` operator";
    let mut finding = Finding::new(QUESTION_MARK, stmt.span, message);
    if !has_mode {
        let text = format!(
            "let {} = {}?;",
            cx.snippet(cx.pat_span(inner)),
            cx.text_at(*init, Prec::Postfix, stmt.span)
        );
        finding = finding.suggest("replace it with", stmt.span, text, Applicability::Maybe);
    }
    cx.lint(*init, finding);
}

/// Whether an expression never gives a value: it leaves.
pub fn diverges(cx: &BodyCx<'_>, e: ExprId) -> bool {
    cx.ty(e).is_never()
        || match cx.kind(e) {
            ExprKind::Block(block, None) => match (block.tail, block.stmts.last()) {
                (Some(tail), _) => diverges(cx, tail),
                (
                    None,
                    Some(Stmt {
                        kind: StmtKind::Expr(e),
                        ..
                    }),
                ) => diverges(cx, *e),
                _ => false,
            },
            ExprKind::Return(_) | ExprKind::Break { .. } | ExprKind::Continue { .. } => true,
            _ => false,
        }
}

/// `let x = match y { Some(x) => x, None => return };`
fn manual_let_else(cx: &BodyCx<'_>, stmt: &Stmt, pat: PatId, init: ExprId) {
    if !cx.wants(MANUAL_LET_ELSE) || !cx.msrv(1, 65) {
        return;
    }
    let (value, inner, body, els) = match cx.kind(init) {
        ExprKind::If {
            cond,
            then,
            els: Some(els),
        } => match cx.kind(*cond) {
            ExprKind::Let { pat, init } => (*init, *pat, *then, *els),
            _ => return,
        },
        ExprKind::Match {
            scrutinee,
            arms,
            source: MatchSource::Normal,
        } => {
            let [a, b] = arms.as_slice() else { return };
            if a.guard.is_some() || b.guard.is_some() {
                return;
            }
            let (happy, other) = if diverges(cx, b.body) { (a, b) } else { (b, a) };
            let is_simple = match cx.pat(other.pat) {
                PatKind::Wild => true,
                PatKind::Path(_) => cx.unit_pat(other.pat).is_some(),
                PatKind::TupleStruct { pats, .. } => {
                    cx.wrapped_pat(other.pat).is_some() && matches!(cx.pat(pats[0]), PatKind::Wild)
                }
                _ => false,
            };
            if !is_simple {
                return;
            }
            (*scrutinee, happy.pat, happy.body, other.body)
        }
        _ => return,
    };
    if !diverges(cx, els) || diverges(cx, body) || cx.span(init).from_expansion() {
        return;
    }
    let bound = cx.bindings(inner);
    let given = cx.peel_blocks(body);
    let is_simple = match (bound.as_slice(), cx.kind(given)) {
        ([local], _) => cx.local(given) == Some(*local),
        ([], _) => cx.is_unit(given),
        (locals, ExprKind::Tuple(es)) => {
            es.len() == locals.len()
                && es
                    .iter()
                    .all(|&e| cx.local(e).is_some_and(|l| locals.contains(&l)))
        }
        _ => false,
    };
    // With `?` it's shorter still.
    let is_try = returned(cx, els).is_some_and(|value| cx.is_none(value))
        && cx
            .wrapped_pat(inner)
            .is_some_and(|(name, _)| name == "Some");
    let is_simple_name = match (cx.pat(pat), cx.kind(given)) {
        (PatKind::Tuple { pats, rest: None }, ExprKind::Tuple(es)) => pats.len() == es.len(),
        (_, ExprKind::Tuple(es)) => es.is_empty(),
        _ => true,
    };
    if !is_simple || is_try && cx.wants(QUESTION_MARK) || !is_simple_name {
        return;
    }
    let mut finding = Finding::new(
        MANUAL_LET_ELSE,
        stmt.span,
        "this could be rewritten as `let...else`",
    );
    if let (Some(outer), [local]) = (cx.pat_local(pat), bound.as_slice()) {
        let name = cx.body.local(*local).name;
        let whole = cx.snippet(cx.pat_span(inner));
        let at = (name.span.lo - cx.pat_span(inner).lo) as usize;
        let after = at + name.as_str().len();
        let els_text = match cx.kind(els) {
            ExprKind::Block(..) => cx.text_in(els, stmt.span).to_owned(),
            _ => format!("{{ {} }}", cx.text_in(els, stmt.span)),
        };
        if whole.get(at..after) == Some(name.as_str()) && !whole.contains("mut ") {
            let text = format!(
                "let {}{}{} = {} else {els_text};",
                &whole[..at],
                match cx.body.local(outer).mutable {
                    true => format!("mut {}", cx.body.local(outer).name.as_str()),
                    false => cx.body.local(outer).name.as_str().to_owned(),
                },
                &whole[after..],
                cx.text_in(value, stmt.span),
            );
            finding = finding.suggest(
                "consider writing",
                stmt.span,
                text,
                Applicability::Placeholders,
            );
        }
    }
    cx.lint(init, finding);
}
