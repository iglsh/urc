//! Conditions. After clippy's `needless_bool`, `bool_comparison`, `collapsible_if`, `ifs`,
//! `if_not_else`, `implicit_saturating_sub` and `question_mark`.

use crate::cx::{BodyCx, Prec};
use crate::diag::{Applicability, Finding};
use crate::lint::*;
use crate::same::Same;
use crate::tree::{self, Role, SpanExt};
use urc_hir::*;
use urc_ty::{Ty as Type, TyKind as Kind};

pub fn check(cx: &BodyCx<'_>, e: ExprId, cond: ExprId, then: ExprId, els: Option<ExprId>) {
    if cx.span(e).from_expansion() {
        return;
    }
    if let Some(els) = els {
        needless_bool(cx, e, cond, then, els);
        collapsible_else(cx, then, els);
        not_else(cx, e, cond, then, els);
        bool_to_int(cx, e, cond, then, els);
        then_some(cx, e, cond, then, els);
        manual_saturating_sub(cx, e, cond, then, els);
    } else {
        collapsible(cx, e, cond, then);
        saturating_decrement(cx, e, cond, then);
        super::question::if_return(cx, e, cond, then);
    }
    if !is_else(cx, e) {
        chain(cx, e);
    }
}

/// Whether it's the `if` of an `else if`.
pub fn is_else(cx: &BodyCx<'_>, e: ExprId) -> bool {
    cx.role(e) == Role::Else
}

fn in_braces(cx: &BodyCx<'_>, e: ExprId, text: String) -> String {
    match is_else(cx, e) {
        true => format!("{{ {text} }}"),
        false => text,
    }
}

/// How strong what's around an expression binds.
pub fn prec_around(cx: &BodyCx<'_>, e: ExprId) -> Prec {
    match cx.parent(e).map(|parent| cx.kind(parent)) {
        Some(ExprKind::Binary(op, ..)) => Prec::of(*op),
        Some(ExprKind::Unary(..) | ExprKind::Cast(..)) => Prec::Prefix,
        Some(ExprKind::MethodCall { .. } | ExprKind::Field(..) | ExprKind::Index(..))
            if matches!(cx.role(e), Role::Receiver | Role::Operand) =>
        {
            Prec::Postfix
        }
        _ => Prec::Jump,
    }
}

pub fn has_cfg(cx: &BodyCx<'_>, e: ExprId) -> bool {
    let text = cx.text(e);
    text.contains("cfg(") || text.contains("cfg!(")
}

fn returned_bool(cx: &BodyCx<'_>, e: ExprId) -> Option<(bool, bool)> {
    let inner = cx.peel_stmt_block(e);
    if let ExprKind::Return(Some(value)) = cx.kind(inner) {
        return cx
            .bool_lit(cx.peel_blocks(*value))
            .map(|value| (true, value));
    }
    cx.bool_lit(cx.peel_blocks(e)).map(|value| (false, value))
}

fn needless_bool(cx: &BodyCx<'_>, e: ExprId, cond: ExprId, then: ExprId, els: ExprId) {
    if !cx.wants(NEEDLESS_BOOL) && !cx.wants(NEEDLESS_BOOL_ASSIGN) {
        return;
    }
    let has_let = tree::any(cx.body, cond, &mut |e| {
        matches!(cx.kind(e), ExprKind::Let { .. })
    });
    if has_let || cx.has_comment(cx.span(e)) || has_cfg(cx, e) {
        return;
    }
    let span = cx.span(e);
    let condition = |keep: bool| match keep {
        true => cx.text_in(cond, span).to_owned(),
        false => cx.negated(cond, span),
    };
    if let (Some((returns, a)), Some((also, b))) = (returned_bool(cx, then), returned_bool(cx, els))
        && returns == also
    {
        if a == b {
            let message = format!("this if-then-else expression will always return {a}");
            cx.lint(e, Finding::new(NEEDLESS_BOOL, span, message));
            return;
        }
        let mut text = condition(a);
        if returns {
            text = format!("return {text}");
        }
        text = in_braces(cx, e, text);
        let is_loose = !a || cx.precedence(cond) < prec_around(cx, e);
        if !is_else(cx, e) && prec_around(cx, e) > Prec::Jump && is_loose {
            text = format!("({text})");
        }
        let message = "this if-then-else expression returns a bool literal";
        cx.replace(NEEDLESS_BOOL, e, message, "you can reduce it to", text);
        return;
    }
    let assigned = |e: ExprId| match cx.kind(cx.peel_stmt_block(e)) {
        ExprKind::Assign(place, value) => Some((*place, cx.bool_lit(cx.peel_blocks(*value))?)),
        _ => None,
    };
    if let (Some((place, a)), Some((other, b))) = (assigned(then), assigned(els))
        && cx.same(place, other)
    {
        let name = cx.text_in(place, span);
        let text = match a == b {
            true => format!("{}; {name} = {a};", condition(true)),
            false => format!("{name} = {};", condition(a)),
        };
        let message = "this if-then-else expression assigns a bool literal";
        cx.replace(
            NEEDLESS_BOOL_ASSIGN,
            e,
            message,
            "you can reduce it to",
            in_braces(cx, e, text),
        );
    }
}

/// `if c { return true; } false`
pub fn needless_bool_end(cx: &BodyCx<'_>, e: ExprId, block: &Block) {
    if !cx.wants(NEEDLESS_BOOL) {
        return;
    }
    let (Some(tail), Some(last)) = (block.tail, block.stmts.last()) else {
        return;
    };
    let guard = |stmt: &Stmt| match stmt.kind {
        StmtKind::Expr(e) => match cx.kind(e) {
            ExprKind::If {
                cond,
                then,
                els: None,
            } => match cx.kind(cx.peel_stmt_block(*then)) {
                ExprKind::Return(Some(value)) => Some((e, *cond, *value)),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    };
    let Some((first, cond, value)) = guard(last) else {
        return;
    };
    let unwrap = |e: ExprId| {
        let e = cx.peel_blocks(e);
        if let Some(value) = cx.bool_lit(e) {
            return Some((None, value));
        }
        match cx.kind(e) {
            ExprKind::Call(f, args) if args.len() == 1 => match cx.path_res(*f)? {
                Res::Def(DefKind::Ctor(..), _) => {
                    Some((Some(*f), cx.bool_lit(cx.peel_blocks(args[0]))?))
                }
                _ => None,
            },
            _ => None,
        }
    };
    let (Some((f, a)), Some((g, b))) = (unwrap(value), unwrap(tail)) else {
        return;
    };
    let is_same = match (f, g) {
        (None, None) => true,
        (Some(f), Some(g)) => cx.path_def(f) == cx.path_def(g),
        _ => false,
    };
    let has_let = tree::any(cx.body, cond, &mut |e| {
        matches!(cx.kind(e), ExprKind::Let { .. })
    });
    let span = cx.span(first).to(cx.span(tail));
    if a == b
        || !is_same
        || has_let
        || span.from_expansion()
        || cx.span(tail).from_expansion()
        || block.stmts.len() >= 2 && guard(&block.stmts[block.stmts.len() - 2]).is_some()
        || cx.has_comment(span)
        || cx.snippet(span).contains("cfg")
        || cx.inputs.attributes_in(last.span)
    {
        return;
    }
    let text = match a {
        true => cx.text_in(cond, span).to_owned(),
        false => cx.negated(cond, span),
    };
    let text = match g {
        Some(g) => format!("{}({text})", cx.text_in(g, span)),
        None => text,
    };
    let message = "this `if` guard returns a bool literal and is followed by another";
    let finding = Finding::new(NEEDLESS_BOOL, span, message);
    cx.lint(
        e,
        finding.suggest("you can reduce it to", span, text, Applicability::Exact),
    );
}

/// `x == true`
pub fn bool_comparison(cx: &BodyCx<'_>, e: ExprId, op: BinOpKind, a: ExprId, b: ExprId) {
    use BinOpKind::*;
    if !matches!(op, Eq | Ne | Lt | Gt) || !cx.wants(BOOL_COMPARISON) {
        return;
    }
    if cx.ty(a) != Type::BOOL || cx.ty(b) != Type::BOOL {
        return;
    }
    let is_cfg = |e: ExprId| {
        cx.span(e).from_expansion() && cx.span(e).ctxt.outer_expn().data().name.as_str() == "cfg"
    };
    if is_cfg(a) || is_cfg(b) {
        return;
    }
    let lit = |e: ExprId| cx.bool_lit(cx.peel_blocks(e));
    let unneeded = "are unnecessary";
    let negate = "can be replaced by a negation";
    let (kept, keep, message) = match (op, lit(a), lit(b)) {
        (Eq, Some(true), None) => (b, true, format!("equality checks against true {unneeded}")),
        (Eq, None, Some(true)) => (a, true, format!("equality checks against true {unneeded}")),
        (Eq, Some(false), None) => (b, false, format!("equality checks against false {negate}")),
        (Eq, None, Some(false)) => (a, false, format!("equality checks against false {negate}")),
        (Ne, Some(true), None) => (b, false, format!("inequality checks against true {negate}")),
        (Ne, None, Some(true)) => (a, false, format!("inequality checks against true {negate}")),
        (Ne, Some(false), None) => (
            b,
            true,
            format!("inequality checks against false {unneeded}"),
        ),
        (Ne, None, Some(false)) => (
            a,
            true,
            format!("inequality checks against false {unneeded}"),
        ),
        (Lt, Some(false), None) => (
            b,
            true,
            format!("greater than checks against false {unneeded}"),
        ),
        (Gt, None, Some(false)) => (
            a,
            true,
            format!("greater than checks against false {unneeded}"),
        ),
        (Lt, None, Some(true)) => (
            a,
            false,
            format!("less than comparison against true {negate}"),
        ),
        (Gt, Some(true), None) => (
            b,
            false,
            format!("less than comparison against true {negate}"),
        ),
        (Lt | Gt, None, None) => {
            let span = cx.span(e);
            let (not, other) = if op == Lt { (a, b) } else { (b, a) };
            let not = format!("!{}", cx.text_at(not, Prec::Prefix, span));
            let other = cx.text_at(other, Prec::BitAnd, span);
            let text = if op == Lt {
                format!("{not} & {other}")
            } else {
                format!("{other} & {not}")
            };
            let message = "order comparisons between booleans can be simplified";
            cx.replace(BOOL_COMPARISON, e, message, "try", text);
            return;
        }
        _ => return,
    };
    let span = cx.span(e);
    let text = match keep {
        true => cx.text_in(kept, span).to_owned(),
        false => cx.negated(kept, span),
    };
    cx.replace(BOOL_COMPARISON, e, &message, "try", text);
}

/// The `if` that's alone in a block, and the block.
fn alone(cx: &BodyCx<'_>, e: ExprId) -> Option<ExprId> {
    let ExprKind::Block(block, None) = cx.kind(e) else {
        return None;
    };
    if block.unsafe_ || block.scope.is_some() {
        return None;
    }
    let inner = match (block.stmts.as_slice(), block.tail) {
        ([], Some(tail)) => tail,
        (
            [
                Stmt {
                    kind: StmtKind::Expr(e),
                    ..
                },
            ],
            None,
        ) => *e,
        _ => return None,
    };
    let is_plain = !cx.span(inner).from_expansion() && !cx.levels.has_attributes(cx.span(inner));
    (matches!(cx.kind(inner), ExprKind::If { .. }) && is_plain).then_some(inner)
}

/// Whether there's nothing between the brace of a block and what's in it, before and after.
fn is_bare(cx: &BodyCx<'_>, block: ExprId, inner: ExprId) -> bool {
    let (outer, inner) = (cx.span(block), cx.span(inner));
    let before = cx.snippet(outer.with_hi(inner.lo));
    let after = cx.snippet(outer.with_lo(inner.hi));
    let is_open = |c: char| c.is_whitespace() || c == '{' || c == '(';
    before.chars().all(is_open) && !after.contains("cfg")
}

fn collapsible(cx: &BodyCx<'_>, e: ExprId, cond: ExprId, then: ExprId) {
    if !cx.wants(COLLAPSIBLE_IF) {
        return;
    }
    let Some(inner) = alone(cx, then) else { return };
    let ExprKind::If {
        cond: second,
        then: inner_then,
        els: None,
    } = cx.kind(inner)
    else {
        return;
    };
    let has_let = |e| {
        tree::any_here(cx.body, e, &mut |e| {
            matches!(cx.kind(e), ExprKind::Let { .. })
        })
    };
    let chains = cx.msrv(1, 88) && cx.hir.edition_of(cx.def) >= urc_span::Edition::E2024;
    if !chains && (has_let(cond) || has_let(*second)) || !is_bare(cx, then, inner) {
        return;
    }
    let span = cx.span(e);
    let block = cx.span(then);
    let end = block.with_lo(cx.span(inner).hi);
    let is_paren = cx.snippet(cx.span(inner)).starts_with('(');
    let or = |e: ExprId| matches!(cx.kind(e), ExprKind::Binary(BinOpKind::Or, ..));
    let mut edits = Vec::new();
    for e in [cond, *second] {
        let text = cx.snippet(cx.span(e));
        let before = cx.snippet(cx.span(e).with_lo(cx.span(e).lo.saturating_sub(1)));
        if or(e) && !before.starts_with('(') && !text.starts_with('(') {
            edits.push((cx.span(e).shrink_to_lo(), "(".to_owned()));
            edits.push((cx.span(e).shrink_to_hi(), ")".to_owned()));
        }
    }
    // From before the brace to the inner `if`.
    let head = cx.snippet(span.with_hi(block.lo));
    let blank = (head.len() - head.trim_end().len()) as u32;
    let start = block
        .with_lo(block.lo - blank)
        .with_hi(cx.span(inner).lo + 2);
    let gap = cx
        .snippet(block.with_lo(block.lo + 1).with_hi(cx.span(inner).lo))
        .to_owned();
    edits.push((start, format!("{gap}&&")));
    edits.push((end, String::new()));
    let finding = Finding::new(COLLAPSIBLE_IF, span, "this `if` statement can be collapsed");
    let has_note = cx.has_comment(end);
    let finding = match is_paren || has_note || cx.span(*inner_then).ctxt != span.ctxt {
        true => finding,
        false => finding.suggest_all("collapse nested if block", edits, Applicability::Exact),
    };
    cx.lint(inner, finding);
}

fn collapsible_else(cx: &BodyCx<'_>, then: ExprId, els: ExprId) {
    if !cx.wants(COLLAPSIBLE_ELSE_IF) {
        return;
    }
    let Some(inner) = alone(cx, els) else { return };
    let has_else =
        |e| alone(cx, e).is_some_and(|e| matches!(cx.kind(e), ExprKind::If { els: Some(_), .. }));
    if has_else(then) && has_else(els) || !is_bare(cx, els, inner) {
        return;
    }
    let block = cx.span(els);
    let message = "this `else { if .. }` block can be collapsed";
    let finding = Finding::new(COLLAPSIBLE_ELSE_IF, block, message);
    if cx.has_comment(block.with_lo(cx.span(inner).hi)) {
        cx.lint(inner, finding);
        return;
    }
    let between = cx.snippet(cx.span(then).with_lo(cx.span(then).hi).with_hi(block.lo));
    let space = if between.ends_with(char::is_whitespace) {
        ""
    } else {
        " "
    };
    let text = dedent(cx.text(inner));
    let text = format!("{space}{text}");
    cx.lint(
        inner,
        finding.suggest(
            "collapse nested if block",
            block,
            text,
            Applicability::Exact,
        ),
    );
}

/// Text with four spaces less at the start of lines, if they all have that.
fn dedent(text: &str) -> String {
    let mut lines = text.lines();
    let first = lines.next().unwrap_or_default().to_owned();
    let rest: Vec<&str> = lines.collect();
    let is_plain = !text.contains('"') && !text.contains("/*");
    if !is_plain
        || !rest
            .iter()
            .all(|line| line.is_empty() || line.starts_with("    "))
    {
        return text.to_owned();
    }
    rest.iter().fold(first, |text, line| {
        text + "\n" + line.get(4..).unwrap_or("")
    })
}

fn not_else(cx: &BodyCx<'_>, e: ExprId, cond: ExprId, then: ExprId, els: ExprId) {
    if !cx.wants(IF_NOT_ELSE)
        || is_else(cx, e)
        || !matches!(cx.kind(els), ExprKind::Block(..))
        || cx.span(cond).from_expansion()
    {
        return;
    }
    let span = cx.span(e);
    let (message, text) = match cx.kind(cond) {
        ExprKind::Unary(UnOp::Not, inner) => (
            "unnecessary boolean `not` operation",
            cx.text_in(*inner, span).to_owned(),
        ),
        ExprKind::Binary(BinOpKind::Ne, a, b) if !cx.is_lit(*b, 0) => (
            "unnecessary `!=` operation",
            format!("{} == {}", cx.text_in(*a, span), cx.text_in(*b, span)),
        ),
        _ => return,
    };
    let text = format!(
        "if {text} {} else {}",
        cx.text_in(els, span),
        cx.text_in(then, span)
    );
    cx.replace(IF_NOT_ELSE, e, message, "try", text);
}

fn bool_to_int(cx: &BodyCx<'_>, e: ExprId, cond: ExprId, then: ExprId, els: ExprId) {
    if !cx.wants(BOOL_TO_INT_WITH_IF) || cx.in_const(e) {
        return;
    }
    let lit = |e: ExprId| {
        let inner = cx.peel_blocks(e);
        let is_plain =
            !cx.span(inner).from_expansion() && matches!(cx.kind(e), ExprKind::Block(..));
        cx.int_lit(inner).filter(|value| *value < 2 && is_plain)
    };
    let (Some(a), Some(b)) = (lit(then), lit(els)) else {
        return;
    };
    let has_let = tree::any(cx.body, cond, &mut |e| {
        matches!(cx.kind(e), ExprKind::Let { .. })
    });
    if a == b || has_let {
        return;
    }
    let span = cx.span(e);
    let text = if a == 1 {
        cx.text_in(cond, span).to_owned()
    } else {
        cx.negated(cond, span)
    };
    let text = format!("{}::from({text})", urc_ty::print::ty_to_string(cx.ty(then)));
    let message = "boolean to int conversion using if";
    match cx.has_comment(span) {
        true => cx.replace_maybe(
            BOOL_TO_INT_WITH_IF,
            e,
            message,
            "replace with from",
            in_braces(cx, e, text),
        ),
        false => cx.replace(
            BOOL_TO_INT_WITH_IF,
            e,
            message,
            "replace with from",
            in_braces(cx, e, text),
        ),
    }
}

fn then_some(cx: &BodyCx<'_>, e: ExprId, cond: ExprId, then: ExprId, els: ExprId) {
    if !cx.wants(IF_THEN_SOME_ELSE_NONE) || is_else(cx, e) || cx.in_const(e) || !cx.msrv(1, 50) {
        return;
    }
    let ExprKind::Block(block, None) = cx.kind(then) else {
        return;
    };
    let Some(("Some", value)) = block.tail.and_then(|tail| cx.wrapped(tail)) else {
        return;
    };
    let has_let = tree::any(cx.body, cond, &mut |e| {
        matches!(cx.kind(e), ExprKind::Let { .. })
    });
    if !cx.is_none(cx.peel_blocks(els)) || cx.can_leave(then) || has_let {
        return;
    }
    let span = cx.span(e);
    let is_eager = block.stmts.is_empty() && cx.is_pure(value) && cx.msrv(1, 62);
    let method = if is_eager { "then_some" } else { "then" };
    let finding = Finding::new(
        IF_THEN_SOME_ELSE_NONE,
        span,
        format!("this could be simplified with `bool::{method}`"),
    );
    if !block.stmts.is_empty() || cx.is_adjusted(value) {
        cx.lint(e, finding);
        return;
    }
    let (cond, value) = (
        cx.text_at(cond, Prec::Postfix, span),
        cx.text_in(value, span),
    );
    let text = match is_eager {
        true => format!("{cond}.then_some({value})"),
        false => format!("{cond}.then(|| {value})"),
    };
    cx.lint(e, finding.suggest("try", span, text, Applicability::Exact));
}

/// `if a > b { a - b } else { 0 }`
fn manual_saturating_sub(cx: &BodyCx<'_>, e: ExprId, cond: ExprId, then: ExprId, els: ExprId) {
    use BinOpKind::*;
    if !cx.wants(IMPLICIT_SATURATING_SUB) && !cx.wants(INVERTED_SATURATING_SUB) {
        return;
    }
    let ExprKind::Binary(op, a, b) = cx.kind(cond) else {
        return;
    };
    if !matches!(cx.ty(*a).kind(), Kind::Uint(_)) || !cx.is_pure(*a) || !cx.is_pure(*b) {
        return;
    }
    let (big, little) = match op {
        Gt | Ge => (*a, *b),
        Lt | Le => (*b, *a),
        _ => return,
    };
    let (then, els) = (cx.peel_blocks(then), cx.peel_blocks(els));
    let (big, little, value) = match (cx.is_lit(then, 0), cx.is_lit(els, 0)) {
        (false, true) => (big, little, then),
        (true, false) => (little, big, els),
        _ => return,
    };
    let ExprKind::Binary(Sub, x, y) = cx.kind(value) else {
        return;
    };
    let same = Same::without_effects(cx);
    let span = cx.span(e);
    if same.exprs(*x, big) && same.exprs(*y, little) {
        if cx.in_const(e) && !cx.msrv(1, 47) {
            return;
        }
        let mut base = cx.text_at(big, Prec::Postfix, span);
        if cx
            .lit(big)
            .is_some_and(|lit| lit.suffix.as_str().is_empty())
        {
            base = format!("{base}_{}", urc_ty::print::ty_to_string(cx.ty(big)));
        }
        let text = format!("{base}.saturating_sub({})", cx.text_in(little, span));
        let message = "manual arithmetic check found";
        cx.replace(
            IMPLICIT_SATURATING_SUB,
            e,
            message,
            "replace it with",
            in_braces(cx, e, text),
        );
    } else if same.exprs(*x, little) && same.exprs(*y, big) {
        let (a, b) = (
            cx.text_at(big, Prec::Sum, span),
            cx.text_at(little, Prec::Product, span),
        );
        let between = cx
            .span(cond)
            .with_lo(cx.span(*a_of(cond, cx)).hi)
            .with_hi(cx.span(*b_of(cond, cx)).lo);
        let written = cx.snippet(between);
        let start = between.lo + (written.len() - written.trim_start().len()) as u32;
        let at = between
            .with_lo(start)
            .with_hi(start + op.as_str().len() as u32);
        let message = "inverted arithmetic check before subtraction";
        let finding = Finding::new(INVERTED_SATURATING_SUB, at, message)
            .note_at(
                cx.span(value),
                format!("this subtraction underflows when `{b} < {a}`"),
            )
            .suggest(
                "try replacing it with",
                cx.span(value),
                format!("{a} - {b}"),
                Applicability::Maybe,
            );
        cx.lint(e, finding);
    }
}

fn a_of<'a>(e: ExprId, cx: &BodyCx<'a>) -> &'a ExprId {
    match cx.kind(e) {
        ExprKind::Binary(_, a, _) => a,
        _ => unreachable!("a comparison"),
    }
}

fn b_of<'a>(e: ExprId, cx: &BodyCx<'a>) -> &'a ExprId {
    match cx.kind(e) {
        ExprKind::Binary(_, _, b) => b,
        _ => unreachable!("a comparison"),
    }
}

/// `if i != 0 { i -= 1; }`
fn saturating_decrement(cx: &BodyCx<'_>, e: ExprId, cond: ExprId, then: ExprId) {
    use BinOpKind::*;
    if !cx.wants(IMPLICIT_SATURATING_SUB) || cx.in_const(e) && !cx.msrv(1, 47) {
        return;
    }
    let ExprKind::Binary(op, a, b) = cx.kind(cond) else {
        return;
    };
    let inner = cx.peel_stmt_block(then);
    let place = match cx.kind(inner) {
        ExprKind::AssignOp(Sub, place, one) if cx.is_lit(*one, 1) => *place,
        ExprKind::Assign(place, value) => match cx.kind(*value) {
            ExprKind::Binary(Sub, x, one) if cx.is_lit(*one, 1) && cx.same(*place, *x) => *place,
            _ => return,
        },
        _ => return,
    };
    let Some(local) = cx.local(place) else { return };
    let bound = match (cx.local(*a) == Some(local), cx.local(*b) == Some(local), op) {
        (true, false, Gt | Ne) => *b,
        (false, true, Lt | Ne) => *a,
        _ => return,
    };
    let ty = cx.ty(place);
    if !ty.is_integral() {
        return;
    }
    let is_least = match ty.is_signed() {
        false => cx.is_lit(bound, 0),
        true => match cx.kind(bound) {
            ExprKind::Path(_) | ExprKind::Unary(..) => {
                let least = cx
                    .int_range(ty)
                    .map(|(least, _)| crate::consts::Value::Int(least));
                least.is_some() && cx.constant(bound) == least
            }
            _ => false,
        },
    };
    if !is_least {
        return;
    }
    let name = cx.body.local(local).name.as_str();
    let text = in_braces(cx, e, format!("{name} = {name}.saturating_sub(1);"));
    let message = "implicitly performing saturating subtraction";
    cx.replace(IMPLICIT_SATURATING_SUB, e, message, "try", text);
}

/// `if a { … } else if a { … }`
fn chain(cx: &BodyCx<'_>, e: ExprId) {
    if !cx.wants(IFS_SAME_COND)
        && !cx.wants(IF_SAME_THEN_ELSE)
        && !cx.wants(SAME_FUNCTIONS_IN_IF_CONDITION)
    {
        return;
    }
    let (mut conds, mut blocks) = (Vec::new(), Vec::new());
    let mut at = Some(e);
    while let Some(e) = at {
        match cx.kind(e) {
            ExprKind::If { cond, then, els } if !cx.is_made_up(e) => {
                conds.push(*cond);
                blocks.push(*then);
                at = *els;
            }
            _ => {
                blocks.push(e);
                break;
            }
        }
    }
    if blocks.len() < 2 {
        return;
    }
    let pure = Same::without_effects(cx);
    let any = Same::new(cx);
    for (i, &cond) in conds.iter().enumerate() {
        if cx.span(cond).from_expansion() || matches!(cx.kind(cond), ExprKind::Let { .. }) {
            continue;
        }
        let same: Vec<_> = conds[i + 1..]
            .iter()
            .filter(|&&other| pure.exprs(cond, other))
            .collect();
        if let Some(&&other) = same.first() {
            if conds[..i].iter().any(|&before| pure.exprs(before, cond)) {
                continue;
            }
            let has_cell = tree::any(cx.body, cond, &mut |e| has_cell(cx, cx.ty(e)));
            if !has_cell {
                let finding = Finding::new(
                    IFS_SAME_COND,
                    cx.span(cond),
                    "these `if` branches have the same condition",
                );
                cx.lint(cond, finding.also(cx.span(other), ""));
            }
            continue;
        }
        if let Some(&other) = conds[i + 1..].iter().find(|&&other| any.exprs(cond, other))
            && !conds[..i].iter().any(|&before| any.exprs(before, cond))
        {
            let message = "these `if` branches have the same function call";
            let finding = Finding::new(SAME_FUNCTIONS_IN_IF_CONDITION, cx.span(cond), message);
            cx.lint(cond, finding.also(cx.span(other), ""));
        }
    }
    if !cx.wants(IF_SAME_THEN_ELSE) {
        return;
    }
    for i in 0..blocks.len() - 1 {
        let (a, b) = (blocks[i], blocks[i + 1]);
        let has_let = |index: usize| {
            conds.get(index).is_some_and(|&cond| {
                tree::any(cx.body, cond, &mut |e| {
                    matches!(cx.kind(e), ExprKind::Let { .. })
                })
            })
        };
        let notes = |e: ExprId| crate::cx::comments(cx.text(e));
        if has_let(i)
            || has_let(i + 1)
            || notes(a) != notes(b)
            || !any.exprs(a, b)
            || !cx.same_macros(a, b)
            || has_cfg(cx, a)
            || has_cfg(cx, b)
            || is_todo(cx, a)
        {
            continue;
        }
        let finding = Finding::new(
            IF_SAME_THEN_ELSE,
            cx.span(a),
            "this `if` has identical blocks",
        );
        cx.lint(e, finding.note_at(cx.span(b), "same as this"));
    }
}

/// `todo!()` and the like: the arms will be different.
pub fn is_todo(cx: &BodyCx<'_>, e: ExprId) -> bool {
    tree::any(cx.body, e, &mut |e| {
        let span = cx.span(e);
        span.from_expansion()
            && matches!(
                span.ctxt.outer_expn().data().name.as_str(),
                "todo" | "unimplemented"
            )
    })
}

fn has_cell(cx: &BodyCx<'_>, ty: Type) -> bool {
    let mut found = false;
    ty.walk(&mut |ty| {
        found |= cx.std_ty(ty).is_some_and(|name| {
            matches!(
                name,
                "Cell" | "RefCell" | "UnsafeCell" | "OnceCell" | "Mutex" | "RwLock" | "OnceLock"
            ) || name.starts_with("Atomic")
        });
    });
    found
}
