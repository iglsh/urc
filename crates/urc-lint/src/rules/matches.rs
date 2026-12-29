//! `match` and `if let`. After clippy's `matches`.

use super::ifs::{has_cfg, is_else, prec_around};
use super::question::diverges;
use crate::cx::{BodyCx, Prec};
use crate::diag::{Applicability, Finding};
use crate::lint::*;
use crate::same::Same;
use crate::tree::{self, Role, SpanExt};
use urc_hir::*;
use urc_ty::{Ty as Type, TyKind as Kind};

pub fn check(cx: &BodyCx<'_>, e: ExprId, scrutinee: ExprId, arms: &[Arm]) {
    let span = cx.span(e);
    if span.from_expansion() {
        return;
    }
    wild_in_or(cx, scrutinee, arms);
    if has_cfg(cx, e) {
        return;
    }
    single_match(cx, e, scrutinee, arms);
    match_bool(cx, e, scrutinee, arms);
    if arms.len() >= 2 && !matches_macro(cx, e, scrutinee, arms) {
        same_arms(cx, arms);
    }
    single_binding(cx, e, scrutinee, arms);
    ref_pats(cx, e, scrutinee, arms);
    needless_match(cx, e, scrutinee, arms);
    wild_err(cx, scrutinee, arms);
    overlapping(cx, scrutinee, arms);
    infallible(cx, e, scrutinee, arms);
    str_case(cx, scrutinee, arms);
    for arm in arms {
        redundant_guard(cx, arm);
        collapsible(cx, Some(arms), arm.pat, arm.guard, arm.body, None);
    }
    if let [a, b] = arms
        && a.guard.is_none()
        && b.guard.is_none()
    {
        redundant_pattern(cx, e, scrutinee, a, b);
        two(cx, e, scrutinee, (a.pat, a.body), (Some(b.pat), b.body));
        if !matches!(cx.pat(a.pat), PatKind::Wild) {
            two(cx, e, scrutinee, (b.pat, b.body), (Some(a.pat), a.body));
        }
        as_ref(cx, e, scrutinee, a, b);
    }
}

pub fn if_let(cx: &BodyCx<'_>, e: ExprId, cond: ExprId, then: ExprId, els: Option<ExprId>) {
    let ExprKind::Let { pat, init } = cx.kind(cond) else {
        return;
    };
    if cx.span(e).from_expansion() || has_cfg(cx, e) {
        return;
    }
    if let Some(els) = els {
        if !matches_if(cx, e, *pat, *init, then, els) {
            two(cx, e, *init, (*pat, then), (None, els));
        }
        option_if_let(cx, e, *pat, *init, then, els);
    }
    collapsible(cx, None, *pat, None, then, els);
}

/// `if let Ok(_) = x`, wherever the condition is.
pub fn let_(cx: &BodyCx<'_>, e: ExprId, pat: PatId, init: ExprId) {
    if cx.span(e).from_expansion() {
        return;
    }
    // `while let Some(_) = iter.next()` should be a `for`.
    let is_loop = cx.role(e) == Role::Cond
        && cx.parent(e).is_some_and(|parent| cx.is_made_up(parent))
        && cx.std_call(init) == Some("Iterator::next");
    if cx.wants(REDUNDANT_PATTERN_MATCHING)
        && !is_loop
        && let Some(method) = method_for(cx, pat, init)
    {
        let base = cx.peel_refs_of(init);
        let text = format!("{}.{method}", cx.text_at(base, Prec::Postfix, cx.span(e)));
        let drops = cx.has_significant_drop(cx.ty(init));
        let message = format!("redundant pattern matching, consider using `{method}`");
        let span = cx.pat_span(pat);
        let finding = Finding::new(REDUNDANT_PATTERN_MATCHING, span, message);
        let how = if drops {
            Applicability::Maybe
        } else {
            Applicability::Exact
        };
        cx.lint(e, finding.suggest("try", cx.span(e), text, how));
        return;
    }
    equatable(cx, e, pat, init);
}

/// `is_some()` and the like, for a pattern that says nothing else.
fn method_for(cx: &BodyCx<'_>, pat: PatId, init: ExprId) -> Option<&'static str> {
    let mut pat = pat;
    while let PatKind::Ref(inner, _) = cx.pat(pat) {
        pat = *inner;
    }
    let ty = cx.std_ty(cx.peel_refs(cx.ty(init)))?;
    let is_wild = |p: PatId| matches!(cx.pat(p), PatKind::Wild);
    let written = |path: &QPath| match path {
        QPath::Resolved(_, path) => match path.res {
            Res::Def(DefKind::Variant | DefKind::Ctor(..), def) => Some(cx.hir.name(def).as_str()),
            _ => None,
        },
        _ => None,
    };
    let (name, is_unit) = match cx.pat(pat) {
        PatKind::TupleStruct { path, pats, rest } => {
            if !(pats.is_empty() && rest.is_some() || pats.len() == 1 && is_wild(pats[0])) {
                return None;
            }
            (written(path)?, false)
        }
        PatKind::Path(path) => (written(path)?, true),
        _ => return None,
    };
    match (ty, name, is_unit) {
        ("Option", "Some", false) => Some("is_some()"),
        ("Option", "None", true) => Some("is_none()"),
        ("Result", "Ok", false) => Some("is_ok()"),
        ("Result", "Err", false) => Some("is_err()"),
        ("Poll", "Ready", false) => Some("is_ready()"),
        ("Poll", "Pending", true) => Some("is_pending()"),
        ("IpAddr", "V4", false) => Some("is_ipv4()"),
        ("IpAddr", "V6", false) => Some("is_ipv6()"),
        _ => None,
    }
}

/// `match x { Ok(_) => true, Err(_) => false }`
fn redundant_pattern(cx: &BodyCx<'_>, e: ExprId, scrutinee: ExprId, a: &Arm, b: &Arm) {
    if !cx.wants(REDUNDANT_PATTERN_MATCHING) {
        return;
    }
    let lit = |arm: &Arm| cx.bool_lit(cx.peel_blocks(arm.body));
    let (Some(x), Some(y)) = (lit(a), lit(b)) else {
        return;
    };
    let Some(first) = method_for(cx, a.pat, scrutinee) else {
        return;
    };
    let is_rest =
        matches!(cx.pat(b.pat), PatKind::Wild) || method_for(cx, b.pat, scrutinee).is_some();
    if x == y || !is_rest {
        return;
    }
    let method = match (x, first) {
        (true, method) => method,
        (false, "is_some()") => "is_none()",
        (false, "is_none()") => "is_some()",
        (false, "is_ok()") => "is_err()",
        (false, "is_err()") => "is_ok()",
        (false, "is_ready()") => "is_pending()",
        (false, "is_pending()") => "is_ready()",
        (false, "is_ipv4()") => "is_ipv6()",
        (false, _) => "is_ipv4()",
    };
    let base = cx.peel_refs_of(scrutinee);
    let text = format!("{}.{method}", cx.text_at(base, Prec::Postfix, cx.span(e)));
    let message = format!("redundant pattern matching, consider using `{method}`");
    cx.replace(REDUNDANT_PATTERN_MATCHING, e, &message, "try", text);
}

fn is_nothing(cx: &BodyCx<'_>, e: ExprId) -> bool {
    match cx.kind(e) {
        ExprKind::Block(block, None) => match block.tail {
            None => block.stmts.is_empty() && !cx.has_comment(cx.span(e)),
            Some(tail) => {
                block.stmts.is_empty() && is_nothing(cx, tail) && !cx.has_comment(cx.span(e))
            }
        },
        ExprKind::Tuple(es) => es.is_empty(),
        _ => false,
    }
}

/// Whether the arm's pattern is simply what the other one leaves.
fn is_rest(cx: &BodyCx<'_>, pat: PatId, first: PatId) -> bool {
    match (cx.pat(pat), cx.pat(first)) {
        (PatKind::Wild, _) => true,
        (PatKind::Binding { sub: None, .. }, _) => false,
        (PatKind::Tuple { pats, .. }, PatKind::Tuple { pats: firsts, .. }) => {
            pats.iter().all(|&p| matches!(cx.pat(p), PatKind::Wild))
                || pats.len() == firsts.len()
                    && pats
                        .iter()
                        .zip(firsts)
                        .filter(|(p, _)| !matches!(cx.pat(**p), PatKind::Wild))
                        .count()
                        == 1
                    && pats.iter().zip(firsts).all(|(&p, &q)| {
                        matches!(cx.pat(p), PatKind::Wild)
                            || is_rest(cx, p, q) && is_plain(cx, first, q)
                    })
        }
        (PatKind::Ref(p, _), PatKind::Ref(q, _)) => is_rest(cx, *p, *q),
        (PatKind::Path(path), _) => {
            let is_whole = match cx.pat(first) {
                PatKind::TupleStruct { pats, .. } => !pats.iter().any(|&p| cx.is_refutable(p)),
                _ => false,
            };
            is_whole && cx.variant(path) == Some("None")
        }
        (PatKind::TupleStruct { path, pats, .. }, _) => {
            let is_whole = pats.iter().all(|&p| matches!(cx.pat(p), PatKind::Wild));
            is_whole
                && cx.variant(path).is_some()
                && match cx.pat(first) {
                    PatKind::Path(_) => true,
                    PatKind::TupleStruct {
                        path: other, pats, ..
                    } => {
                        cx.variant(other) != cx.variant(path)
                            && !pats.iter().any(|&p| cx.is_refutable(p))
                    }
                    _ => false,
                }
        }
        _ => false,
    }
}

/// Whether all but one element of a tuple pattern fit anything.
fn is_plain(cx: &BodyCx<'_>, whole: PatId, but: PatId) -> bool {
    match cx.pat(whole) {
        PatKind::Tuple { pats, .. } => pats.iter().all(|&p| p == but || !cx.is_refutable(p)),
        _ => false,
    }
}

fn single_match(cx: &BodyCx<'_>, e: ExprId, scrutinee: ExprId, arms: &[Arm]) {
    let [first, second] = arms else { return };
    if !cx.wants(SINGLE_MATCH) && !cx.wants(SINGLE_MATCH_ELSE) {
        return;
    }
    if first.guard.is_some() || second.guard.is_some() || cx.ty(scrutinee) == Type::BOOL {
        return;
    }
    if matches!(cx.pat(first.pat), PatKind::Or(_)) || !is_rest(cx, second.pat, first.pat) {
        return;
    }
    let first_is_wild = !cx.is_refutable(first.pat);
    let is_empty = is_nothing(cx, second.body);
    let after = cx.span(e).with_lo(cx.span_in(first.body, cx.span(e)).hi);
    if first_is_wild && !is_empty || is_empty && cx.has_comment(after) {
        return;
    }
    let els = match is_empty {
        true if cx.ty(e).is_unit() => None,
        true => return,
        false => {
            // More than an expression: that's better read as an `else`.
            let ExprKind::Block(block, None) = cx.kind(second.body) else {
                return;
            };
            if block.stmts.len() + usize::from(block.tail.is_some()) < 2 && block.stmts.is_empty()
                || block.unsafe_
                || cx.span(second.body).from_expansion()
                || !cx.wants(SINGLE_MATCH_ELSE)
            {
                return;
            }
            Some(second.body)
        }
    };
    if els.is_some()
        && !cx.ty(e).is_unit()
        && !matches!(cx.pat(second.pat), PatKind::Wild)
        && first_is_wild
    {
        return;
    }
    let span = cx.span(e);
    let lint = if els.is_some() {
        SINGLE_MATCH_ELSE
    } else {
        SINGLE_MATCH
    };
    let block = |e: ExprId| match cx.kind(e) {
        ExprKind::Block(block, None) if !block.unsafe_ && !cx.span(e).from_expansion() => {
            cx.text_in(e, span).to_owned()
        }
        _ => format!("{{ {} }}", cx.text_in(e, span)),
    };
    let els_text = els
        .map(|els| format!(" else {}", block(els)))
        .unwrap_or_default();
    let mut pat = first.pat;
    while let PatKind::Ref(inner, _) = cx.pat(pat) {
        pat = *inner;
    }
    let is_value = match cx.pat(pat) {
        PatKind::Lit(_) => true,
        PatKind::Path(_) if !first_is_wild => {
            let ty = cx.peel_refs(cx.ty(scrutinee));
            cx.std_trait("PartialEq")
                .is_some_and(|eq| cx.holds(eq, ty, &[ty]))
        }
        _ => false,
    };
    if first_is_wild {
        let message = "this pattern is irrefutable, `match` is useless";
        let text = cx.text_in(first.body, span).to_owned();
        cx.replace_maybe(lint, e, message, "try", text);
        return;
    }
    let pat_text = |p: PatId| cx.snippet(cx.pat_span(p));
    let (message, text) = match is_value {
        true => {
            let mut depth = 0;
            let mut ty = cx.ty(scrutinee);
            while let Kind::Ref(inner, _) = *ty.kind() {
                ty = inner;
                depth += 1;
            }
            if let PatKind::Lit(lit) = cx.pat(pat)
                && matches!(cx.ty(*lit).kind(), Kind::Ref(..))
            {
                depth = usize::saturating_sub(depth, 1);
            }
            let (mut base, mut stars) = (scrutinee, depth);
            while stars > 0
                && let ExprKind::AddrOf(BorrowKind::Ref, _, inner) = cx.kind(base)
            {
                base = *inner;
                stars -= 1;
            }
            let text = format!(
                "if {}{} == {} {}{els_text}",
                "*".repeat(stars),
                cx.text_at(base, Prec::BitOr, span),
                pat_text(pat),
                block(first.body)
            );
            (
                "you seem to be trying to use `match` for an equality check. Consider using `if`",
                text,
            )
        }
        false => (
            "you seem to be trying to use `match` for destructuring a single pattern. Consider using `if let`",
            format!(
                "if let {} = {} {}{els_text}",
                pat_text(first.pat),
                cx.text_in(scrutinee, span),
                block(first.body)
            ),
        ),
    };
    cx.replace(lint, e, message, "try", text);
}

fn match_bool(cx: &BodyCx<'_>, e: ExprId, scrutinee: ExprId, arms: &[Arm]) {
    if !cx.wants(MATCH_BOOL) || cx.ty(scrutinee) != Type::BOOL {
        return;
    }
    if !arms
        .iter()
        .all(|arm| matches!(cx.pat(arm.pat), PatKind::Wild | PatKind::Lit(_)))
    {
        return;
    }
    let mut finding = Finding::new(MATCH_BOOL, cx.span(e), "`match` on a boolean expression");
    let value = |p: PatId| match cx.pat(p) {
        PatKind::Lit(e) => cx.bool_lit(*e),
        _ => None,
    };
    if let [a, b] = arms
        && a.guard.is_none()
        && b.guard.is_none()
    {
        let sides = match (value(a.pat), value(b.pat)) {
            (Some(true), _) | (None, Some(false)) => Some((a.body, b.body)),
            (Some(false), _) | (None, Some(true)) => Some((b.body, a.body)),
            _ => None,
        };
        if let Some((yes, no)) = sides {
            let span = cx.span(e);
            let block = |e: ExprId| match cx.kind(e) {
                ExprKind::Block(..) => cx.text_in(e, span).to_owned(),
                _ => format!("{{ {} }}", cx.text_in(e, span)),
            };
            let text = match (is_nothing(cx, yes), is_nothing(cx, no)) {
                (false, false) => Some(format!(
                    "if {} {} else {}",
                    cx.text_in(scrutinee, span),
                    block(yes),
                    block(no)
                )),
                (false, true) => Some(format!("if {} {}", cx.text_in(scrutinee, span), block(yes))),
                (true, false) => Some(format!("if {} {}", cx.negated(scrutinee, span), block(no))),
                (true, true) => None,
            };
            if let Some(text) = text {
                finding = finding.suggest(
                    "consider using an `if`/`else` expression",
                    span,
                    text,
                    Applicability::Exact,
                );
            }
        }
    }
    cx.lint(e, finding);
}

/// `match x { A | B => true, _ => false }`
fn matches_macro(cx: &BodyCx<'_>, e: ExprId, scrutinee: ExprId, arms: &[Arm]) -> bool {
    if !cx.wants(MATCH_LIKE_MATCHES_MACRO) || !cx.msrv(1, 42) {
        return false;
    }
    let (Some(last), Some((first, more))) = (arms.last(), arms[..arms.len() - 1].split_first())
    else {
        return false;
    };
    let lit = |arm: &Arm| {
        let body = cx.peel_blocks(arm.body);
        cx.bool_lit(body).filter(|_| {
            !cx.span(body).from_expansion() && !cx.levels.has_attributes(cx.span(arm.body))
        })
    };
    let (Some(value), Some(other)) = (lit(first), lit(last)) else {
        return false;
    };
    let same = |arm: &Arm| lit(arm) == Some(value) && arm.guard.is_none();
    if value == other
        || !matches!(cx.pat(last.pat), PatKind::Wild)
        || last.guard.is_some()
        || !more.iter().all(same)
        || !more.is_empty() && first.guard.is_some()
        || !cx.bindings(first.pat).is_empty() && first.guard.is_none() && !more.is_empty()
    {
        return false;
    }
    let has_let = |e: ExprId| {
        tree::any(cx.body, e, &mut |e| {
            matches!(cx.kind(e), ExprKind::Let { .. })
        })
    };
    if cx.has_comment(cx.span(e)) || first.guard.is_some_and(has_let) {
        return false;
    }
    // Another lint says that better.
    if arms.len() == 2 && first.guard.is_none() && method_for(cx, first.pat, scrutinee).is_some() {
        return false;
    }
    if arms
        .iter()
        .any(|arm| cx.inputs.attributes_in(cx.pat_span(arm.pat)))
    {
        return false;
    }
    let pats: Vec<&str> = arms[..arms.len() - 1]
        .iter()
        .map(|arm| cx.snippet(cx.pat_span(arm.pat)))
        .collect();
    report_matches(
        cx,
        e,
        scrutinee,
        &pats.join(" | "),
        first.guard,
        value,
        "match",
    );
    true
}

/// `if let A = x { true } else { false }`
fn matches_if(
    cx: &BodyCx<'_>,
    e: ExprId,
    pat: PatId,
    init: ExprId,
    then: ExprId,
    els: ExprId,
) -> bool {
    if !cx.wants(MATCH_LIKE_MATCHES_MACRO) || !cx.msrv(1, 42) {
        return false;
    }
    let lit = |e: ExprId| cx.bool_lit(cx.peel_blocks(e));
    let (Some(a), Some(b)) = (lit(then), lit(els)) else {
        return false;
    };
    if a == b || method_for(cx, pat, init).is_some() {
        return false;
    }
    report_matches(
        cx,
        e,
        init,
        cx.snippet(cx.pat_span(pat)),
        None,
        a,
        "if let .. else",
    );
    true
}

fn report_matches(
    cx: &BodyCx<'_>,
    e: ExprId,
    value: ExprId,
    pat: &str,
    guard: Option<ExprId>,
    keep: bool,
    what: &str,
) {
    let span = cx.span(e);
    let mut base = value;
    // `matches!` takes the reference by itself.
    if let ExprKind::AddrOf(BorrowKind::Ref, Mutability::Not, inner) = cx.kind(value)
        && !cx.span(value).from_expansion()
    {
        base = *inner;
    }
    let guard = match guard {
        Some(guard) => format!(" if {}", cx.text_in(guard, span)),
        None => String::new(),
    };
    let not = if keep { "" } else { "!" };
    let mut text = format!("{not}matches!({}, {pat}{guard})", cx.text_in(base, span));
    if is_else(cx, e) {
        text = format!("{{ {text} }}");
    } else if !keep && prec_around(cx, e) > Prec::Prefix {
        text = format!("({text})");
    }
    let message = format!("{what} expression looks like `matches!` macro");
    cx.replace(
        MATCH_LIKE_MATCHES_MACRO,
        e,
        &message,
        "use `matches!` directly",
        text,
    );
}

/// Arms with the same body that could be one.
fn same_arms(cx: &BodyCx<'_>, arms: &[Arm]) {
    if !cx.wants(MATCH_SAME_ARMS) {
        return;
    }
    let mut done = vec![false; arms.len()];
    for (i, a) in arms.iter().enumerate() {
        if done[i] || super::ifs::is_todo(cx, a.body) {
            continue;
        }
        let mut group = Vec::new();
        for (j, b) in arms.iter().enumerate().skip(i + 1) {
            let same = Same::new(cx);
            let is_same = same.bind(a.pat, b.pat)
                && same.maybe(a.guard, b.guard)
                && same.exprs(a.body, b.body)
                && cx.same_macros(a.body, b.body)
                && crate::cx::comments(cx.text(a.body)) == crate::cx::comments(cx.text(b.body));
            // Those between them must not take what one is moved over.
            let is_wild = matches!(cx.pat(b.pat), PatKind::Wild);
            let moved = if is_wild { a.pat } else { b.pat };
            if is_same
                && arms[i + 1..j]
                    .iter()
                    .all(|arm| are_apart(cx, arm.pat, moved) || group.contains(&arm.pat))
            {
                done[j] = true;
                group.push(b.pat);
            }
        }
        let Some(&last) = group.last() else { continue };
        if matches!(cx.pat(last), PatKind::Wild) {
            if cx.is_on(a.body, NON_EXHAUSTIVE_OMITTED_PATTERNS) {
                continue;
            }
            let arm = &arms[arms.iter().position(|arm| arm.pat == last).unwrap_or(i)];
            let span = cx
                .pat_span(last)
                .to(cx.span_in(arm.body, cx.pat_span(last)));
            let message = "this match arm has an identical body to another arm";
            let finding =
                Finding::new(MATCH_SAME_ARMS, span, message).help("try removing the other arm");
            cx.lint(arm.body, finding.also(cx.pat_span(a.pat), "this arm"));
        } else {
            let span = cx
                .pat_span(a.pat)
                .to(cx.span_in(a.body, cx.pat_span(a.pat)));
            let mut finding = Finding::new(
                MATCH_SAME_ARMS,
                span,
                "these match arms have identical bodies",
            );
            for pat in group {
                finding = finding.also(cx.pat_span(pat), "");
            }
            cx.lint(a.body, finding);
        }
    }
}

/// Whether no value fits both patterns, as far as that's easily seen.
fn are_apart(cx: &BodyCx<'_>, a: PatId, b: PatId) -> bool {
    match (cx.pat(a), cx.pat(b)) {
        (PatKind::Or(pats), _) => pats.iter().all(|&a| are_apart(cx, a, b)),
        (_, PatKind::Or(pats)) => pats.iter().all(|&b| are_apart(cx, a, b)),
        (PatKind::Lit(x), PatKind::Lit(y)) => {
            cx.lit(*x).is_some() && cx.lit(*y).is_some() && !cx.same(*x, *y)
        }
        (PatKind::Ref(a, _), PatKind::Ref(b, _)) => are_apart(cx, *a, *b),
        (
            PatKind::Tuple {
                pats: a,
                rest: None,
            },
            PatKind::Tuple {
                pats: b,
                rest: None,
            },
        ) => a.iter().zip(b).any(|(&a, &b)| are_apart(cx, a, b)),
        _ => {
            let variant = |p: PatId| match cx.pat(p) {
                PatKind::Path(QPath::Resolved(_, path))
                | PatKind::TupleStruct {
                    path: QPath::Resolved(_, path),
                    ..
                }
                | PatKind::Struct {
                    path: QPath::Resolved(_, path),
                    ..
                } => match path.res {
                    Res::Def(DefKind::Variant, def) => Some(def),
                    Res::Def(DefKind::Ctor(..), def) => {
                        let parent = cx.hir.parent(def)?;
                        (cx.hir.def_kind(parent) == DefKind::Variant)
                            .then_some(parent)
                            .or(Some(def))
                    }
                    _ => None,
                },
                _ => None,
            };
            matches!((variant(a), variant(b)), (Some(a), Some(b)) if a != b)
        }
    }
}

/// `match x { y => … }`
fn single_binding(cx: &BodyCx<'_>, e: ExprId, scrutinee: ExprId, arms: &[Arm]) {
    let [arm] = arms else { return };
    if !cx.wants(MATCH_SINGLE_BINDING) || arm.guard.is_some() || cx.is_refutable(arm.pat) {
        return;
    }
    if cx.span(scrutinee).from_expansion() && cx.span(arm.body).from_expansion() {
        return;
    }
    let span = cx.span(e);
    let body = match cx.kind(arm.body) {
        ExprKind::Block(block, None) if !block.unsafe_ => cx.text_in(arm.body, span).to_owned(),
        _ if cx.ty(arm.body).is_unit() => format!("{};", cx.text_in(arm.body, span)),
        _ => cx.text_in(arm.body, span).to_owned(),
    };
    if matches!(cx.pat(arm.pat), PatKind::Wild) {
        let message = "this match could be replaced by its body itself";
        let finding = Finding::new(MATCH_SINGLE_BINDING, span, message);
        let how = if cx.is_pure(scrutinee) {
            Applicability::Exact
        } else {
            Applicability::Maybe
        };
        cx.lint(
            e,
            finding.suggest("consider using the match body instead", span, body, how),
        );
        return;
    }
    let pat = cx.snippet(cx.pat_span(arm.pat));
    let message = "this match could be written as a `let` statement";
    let text = format!("let {pat} = {};\n{body}", cx.text_in(scrutinee, span));
    let text = match cx.role(e) {
        Role::Stmt { .. } | Role::Tail => text,
        _ => format!("{{ {text} }}"),
    };
    // Temporaries of the scrutinee live as long as the `match`, but not as long as a `let`.
    cx.replace_maybe(
        MATCH_SINGLE_BINDING,
        e,
        message,
        "consider using a `let` statement",
        text,
    );
}

/// `match x { &A => …, &B => … }`
fn ref_pats(cx: &BodyCx<'_>, e: ExprId, scrutinee: ExprId, arms: &[Arm]) {
    if !cx.wants(MATCH_REF_PATS) || arms.len() < 2 {
        return;
    }
    let is_ref = |arm: &Arm| match cx.pat(arm.pat) {
        PatKind::Ref(inner, _) if !cx.pat_span(arm.pat).from_expansion() => Some(*inner),
        _ => None,
    };
    if cx.ty(scrutinee).is_never() {
        return;
    }
    let refs = arms.iter().filter(|arm| is_ref(arm).is_some()).count();
    let is_fine = arms
        .iter()
        .all(|arm| is_ref(arm).is_some() || matches!(cx.pat(arm.pat), PatKind::Wild));
    if refs < 2 || !is_fine {
        return;
    }
    let of = cx.span(scrutinee);
    let mut edits = Vec::new();
    let message = match cx.kind(scrutinee) {
        ExprKind::AddrOf(BorrowKind::Ref, Mutability::Not, inner) if !of.from_expansion() => {
            edits.push((of, cx.text_in(*inner, of).to_owned()));
            "you don't need to add `&` to both the expression and the patterns"
        }
        _ => {
            edits.push((of, format!("*{}", cx.text_at(scrutinee, Prec::Prefix, of))));
            "you don't need to add `&` to all patterns"
        }
    };
    for arm in arms {
        if let Some(inner) = is_ref(arm) {
            edits.push((
                cx.pat_span(arm.pat),
                cx.snippet(cx.pat_span(inner)).to_owned(),
            ));
        }
    }
    let finding = Finding::new(MATCH_REF_PATS, cx.span(e), message);
    cx.lint(e, finding.suggest_all("try", edits, Applicability::Exact));
}

/// Whether a body builds just what the pattern matched.
fn gives_back(cx: &BodyCx<'_>, pat: PatId, e: ExprId) -> bool {
    let e = cx.peel_blocks(e);
    if cx.is_adjusted(e) || cx.span(e).from_expansion() {
        return false;
    }
    match (cx.pat(pat), cx.kind(e)) {
        (
            PatKind::Binding {
                mode: BindingMode::Value { .. },
                local,
                sub: None,
            },
            _,
        ) => cx.local(e) == Some(*local),
        (PatKind::Lit(lit), _) => cx.lit(e).is_some() && cx.same(*lit, e),
        (PatKind::Path(QPath::Resolved(_, a)), ExprKind::Path(QPath::Resolved(_, b))) => {
            a.res == b.res
        }
        (
            PatKind::TupleStruct {
                path: QPath::Resolved(_, a),
                pats,
                rest: None,
            },
            ExprKind::Call(f, args),
        ) => {
            cx.path_res(*f) == Some(a.res)
                && pats.len() == args.len()
                && pats.iter().zip(args).all(|(&p, &e)| gives_back(cx, p, e))
        }
        _ => false,
    }
}

/// `match x { A => A, B => B }`
fn needless_match(cx: &BodyCx<'_>, e: ExprId, scrutinee: ExprId, arms: &[Arm]) {
    if !cx.wants(NEEDLESS_MATCH)
        || cx.ty(scrutinee) != cx.ty(e)
        || cx.is_adjusted(e)
        || arms.len() < 2
    {
        return;
    }
    let gives_whole = |arm: &Arm| {
        arm.guard.is_none()
            && (gives_back(cx, arm.pat, arm.body)
                || matches!(cx.pat(arm.pat), PatKind::Wild)
                    && cx.is_pure(scrutinee)
                    && cx.same(cx.peel_blocks(arm.body), scrutinee))
    };
    if arms.iter().all(gives_whole) {
        let text = cx.text_in(scrutinee, cx.span(e)).to_owned();
        let message = "this match expression is unnecessary";
        cx.replace(NEEDLESS_MATCH, e, message, "replace it with", text);
    }
}

fn wild_in_or(cx: &BodyCx<'_>, scrutinee: ExprId, arms: &[Arm]) {
    // Naming what `_` covers now is for others that are added later.
    let is_open = match *cx.peel_refs(cx.ty(scrutinee)).kind() {
        Kind::Adt(def, _) => cx
            .hir
            .get_item(def)
            .is_some_and(|item| item.attrs.non_exhaustive),
        _ => false,
    };
    if !cx.wants(WILDCARD_IN_OR_PATTERNS) || is_open {
        return;
    }
    for arm in arms {
        if let PatKind::Or(pats) = cx.pat(arm.pat)
            && pats.len() > 1
            && pats.iter().any(|&p| matches!(cx.pat(p), PatKind::Wild))
        {
            let message = "wildcard pattern covers any other pattern as it will match anyway";
            let finding = Finding::new(WILDCARD_IN_OR_PATTERNS, cx.pat_span(arm.pat), message);
            cx.lint(arm.body, finding.help("consider handling `_` separately"));
        }
    }
}

/// `Err(_) => panic!()`
fn wild_err(cx: &BodyCx<'_>, scrutinee: ExprId, arms: &[Arm]) {
    if !cx.wants(MATCH_WILD_ERR_ARM)
        || arms.iter().any(|arm| cx.in_const(arm.body))
        || !cx.is(cx.peel_refs(cx.ty(scrutinee)), "Result")
    {
        return;
    }
    for arm in arms {
        let Some(("Err", inner)) = cx.wrapped_pat(arm.pat) else {
            continue;
        };
        let name = match cx.pat(inner) {
            PatKind::Wild => "_".to_owned(),
            PatKind::Binding { local, .. }
                if cx.body.local(*local).name.as_str().starts_with('_')
                    && !cx.uses(arm.body, *local) =>
            {
                cx.body.local(*local).name.as_str().to_owned()
            }
            _ => continue,
        };
        let body = cx.peel_stmt_block(arm.body);
        let is_panic = cx.span(body).from_expansion()
            && cx
                .span(body)
                .ctxt
                .outer_expn()
                .data()
                .name
                .as_str()
                .starts_with("panic");
        if is_panic {
            let message = format!("`Err({name})` matches all errors");
            let finding = Finding::new(MATCH_WILD_ERR_ARM, cx.pat_span(arm.pat), message);
            cx.lint(arm.body, finding.note("match each error separately or use the error output, or use `.expect(msg)` if the error case is unreachable"));
        }
    }
}

/// Integer ranges that meet.
fn overlapping(cx: &BodyCx<'_>, scrutinee: ExprId, arms: &[Arm]) {
    use crate::consts::Value;
    if !cx.wants(MATCH_OVERLAPPING_ARM) || arms.len() < 2 || !cx.ty(scrutinee).is_integral() {
        return;
    }
    let int = |e: ExprId| match cx.constant(e) {
        Some(Value::Int(value)) => Some(value),
        Some(Value::Big(value)) => i128::try_from(value).ok(),
        _ => None,
    };
    let range = cx.int_range(cx.ty(scrutinee));
    let mut found: Vec<(i128, i128, PatId, ExprId)> = Vec::new();
    for arm in arms {
        if arm.guard.is_some() {
            continue;
        }
        match cx.pat(arm.pat) {
            PatKind::Lit(e) => {
                if let Some(value) = int(*e) {
                    found.push((value, value, arm.pat, arm.body));
                }
            }
            PatKind::Range { lo, hi, end } => {
                let lo = match lo {
                    Some(lo) => int(*lo),
                    None => range.map(|(min, _)| min),
                };
                let hi = match hi {
                    Some(hi) => int(*hi).map(|hi| {
                        if *end == RangeEnd::Excluded {
                            hi - 1
                        } else {
                            hi
                        }
                    }),
                    None => range.map(|(_, max)| i128::try_from(max).unwrap_or(i128::MAX)),
                };
                if let (Some(lo), Some(hi)) = (lo, hi) {
                    found.push((lo, hi, arm.pat, arm.body));
                }
            }
            _ => {}
        }
    }
    found.sort_by_key(|(lo, hi, ..)| (*lo, *hi));
    for (i, a) in found.iter().enumerate() {
        for b in &found[i + 1..] {
            let meets = a.0 <= b.1 && b.0 <= a.1;
            // One inside the other is an exception from a rule, and on purpose.
            let is_inside = a.0 >= b.0 && a.1 <= b.1 || b.0 >= a.0 && b.1 <= a.1;
            let starts_same = a.0 == b.0 && a.0 != a.1 && b.0 != b.1;
            if meets && (!is_inside || starts_same && a.1 != b.1) {
                let finding = Finding::new(
                    MATCH_OVERLAPPING_ARM,
                    cx.pat_span(a.2),
                    "some ranges overlap",
                );
                cx.lint(a.3, finding.note_at(cx.pat_span(b.2), "overlaps with this"));
                return;
            }
        }
    }
}

/// Whether a pattern of a tuple struct or variant fits any value.
fn is_only(cx: &BodyCx<'_>, pat: PatId) -> bool {
    let is_single = match cx.types.pat_tys[pat.index()].kind() {
        Kind::Adt(def, _) => cx.tcx.adt_def(*def).variants.len() == 1,
        _ => false,
    };
    is_single
        && !cx
            .body
            .pat_children(pat)
            .into_iter()
            .any(|inner| cx.is_refutable(inner))
}

/// `let x = match y { Wrapper(x) => x };`
fn infallible(cx: &BodyCx<'_>, e: ExprId, scrutinee: ExprId, arms: &[Arm]) {
    let [arm] = arms else { return };
    if !cx.wants(INFALLIBLE_DESTRUCTURING_MATCH) || arm.guard.is_some() || cx.role(e) != Role::Init
    {
        return;
    }
    let PatKind::TupleStruct { path, pats, .. } = cx.pat(arm.pat) else {
        return;
    };
    let ([inner], Some((outer, _))) = (pats.as_slice(), cx.let_of(e)) else {
        return;
    };
    let (Some(local), Some(outer)) = (cx.pat_local(*inner), cx.pat_local(outer)) else {
        return;
    };
    if cx.local(cx.peel_blocks(arm.body)) != Some(local) || !is_only(cx, arm.pat) {
        return;
    }
    let is_ref = matches!(
        cx.pat(*inner),
        PatKind::Binding {
            mode: BindingMode::Ref { .. },
            ..
        }
    );
    let QPath::Resolved(_, path) = path else {
        return;
    };
    let name = cx.snippet(path.span);
    let text = format!(
        "let {name}({}{}) = {};",
        if is_ref { "ref " } else { "" },
        cx.body.local(outer).name.as_str(),
        cx.text_in(scrutinee, cx.span(e))
    );
    let message = "you seem to be trying to use `match` to destructure a single infallible pattern. Consider using `let`";
    let Some(stmt) = cx.stmt_of(e) else { return };
    let finding = Finding::new(INFALLIBLE_DESTRUCTURING_MATCH, stmt, message);
    cx.lint(e, finding.suggest("try", stmt, text, Applicability::Exact));
}

/// `match s.to_lowercase().as_str() { "Foo" => … }`
fn str_case(cx: &BodyCx<'_>, scrutinee: ExprId, arms: &[Arm]) {
    if !cx.wants(MATCH_STR_CASE_MISMATCH) || cx.peel_refs(cx.ty_adjusted(scrutinee)) != Type::STR {
        return;
    }
    let mut at = Some(scrutinee);
    let mut case: Option<&str> = None;
    while let Some(e) = at {
        at = match cx.kind(e) {
            ExprKind::MethodCall {
                receiver, segment, ..
            } => {
                case = match segment.ident.as_str() {
                    name @ ("to_lowercase" | "to_ascii_lowercase" | "to_uppercase"
                    | "to_ascii_uppercase") => Some(name),
                    _ => None,
                };
                if case.is_some()
                    && !matches!(cx.peel_refs(cx.ty_adjusted(*receiver)).kind(), Kind::Str)
                {
                    return;
                }
                if case.is_some() {
                    None
                } else {
                    Some(*receiver)
                }
            }
            ExprKind::Unary(UnOp::Deref, inner) | ExprKind::AddrOf(_, _, inner) => Some(*inner),
            _ => None,
        };
    }
    let Some(case) = case else { return };
    let fits = |text: &str| match case {
        "to_lowercase" => text.chars().all(|c| c.to_lowercase().next() == Some(c)),
        "to_ascii_lowercase" => !text.chars().any(|c| c.is_ascii_uppercase()),
        "to_uppercase" => text.chars().all(|c| c.to_uppercase().next() == Some(c)),
        _ => !text.chars().any(|c| c.is_ascii_lowercase()),
    };
    for arm in arms {
        if let PatKind::Lit(e) = cx.pat(arm.pat)
            && let Some(lit) = cx.lit(*e)
            && !lit.symbol.as_str().contains('\\')
            && !fits(lit.symbol.as_str())
        {
            let text = lit.symbol.as_str();
            let text = match case {
                "to_lowercase" => text.to_lowercase(),
                "to_ascii_lowercase" => text.to_ascii_lowercase(),
                "to_uppercase" => text.to_uppercase(),
                _ => text.to_ascii_uppercase(),
            };
            let span = cx.span(*e);
            let message = "this `match` arm has a differing case than its expression";
            let help = format!("consider changing the case of this arm to respect `{case}`");
            let finding = Finding::new(MATCH_STR_CASE_MISMATCH, span, message);
            cx.lint(
                arm.body,
                finding.suggest(help, span, format!("\"{text}\""), Applicability::Exact),
            );
            return;
        }
    }
}

/// `Some(x) if x == 1`
fn redundant_guard(cx: &BodyCx<'_>, arm: &Arm) {
    let Some(guard) = arm.guard else { return };
    if !cx.wants(REDUNDANT_GUARDS) || cx.span(guard).from_expansion() {
        return;
    }
    let guard = cx.peel_blocks(guard);
    let bound = cx.bindings(arm.pat);
    // Matching on a part of it needs the local for nothing else.
    let is_free = |local: LocalId| {
        bound.contains(&local)
            && !cx.uses(arm.body, local)
            && is_simple_binding(cx, local)
            && cx.count_uses(guard, local) == 1
            && !matches!(cx.pat(arm.pat), PatKind::Or(_))
    };
    let (local, text) = match cx.kind(guard) {
        ExprKind::Let { pat, init } => {
            let Some(local) = cx.local(cx.peel_refs_of(*init)) else {
                return;
            };
            if matches!(
                cx.pat(cx.body.local(local).pat),
                PatKind::Binding {
                    mode: BindingMode::Ref { .. },
                    ..
                }
            ) {
                return;
            }
            if !cx.bindings(*pat).is_empty() && !matches!(cx.kind(*init), ExprKind::Path(_)) {
                return;
            }
            (local, cx.snippet(cx.pat_span(*pat)).to_owned())
        }
        ExprKind::Binary(BinOpKind::Eq, a, b) => {
            let (local, value) = match (cx.local(*a), cx.local(*b)) {
                (Some(local), _) if is_free(local) => (local, *b),
                (_, Some(local)) if is_free(local) => (local, *a),
                _ => return,
            };
            if !can_be_pat(cx, value)
                || cx.ty(value) != cx.ty(if cx.local(*a) == Some(local) { *a } else { *b })
            {
                return;
            }
            let is_ref = matches!(
                cx.pat(cx.body.local(local).pat),
                PatKind::Binding {
                    mode: BindingMode::Ref { .. },
                    ..
                }
            );
            let value = match (is_ref, cx.kind(value)) {
                (true, ExprKind::AddrOf(_, _, inner)) => *inner,
                (true, _) => return,
                _ => value,
            };
            (local, cx.text_in(value, cx.span(guard)).to_owned())
        }
        ExprKind::MethodCall { receiver, .. } if !cx.in_const(guard) => {
            let Some(local) = cx.local(*receiver) else {
                return;
            };
            match (cx.std_call(guard), cx.ty(*receiver).kind()) {
                (Some("str::is_empty"), Kind::Ref(..)) => (local, "\"\"".to_owned()),
                (Some("slice::is_empty"), Kind::Ref(..) | Kind::Array(..)) => {
                    (local, "[]".to_owned())
                }
                _ => return,
            }
        }
        _ => return,
    };
    if !is_free(local) {
        return;
    }
    let pat = cx.body.local(local).pat;
    let span = cx.span(guard);
    let whole = cx.pat_span(arm.pat);
    let finding = Finding::new(REDUNDANT_GUARDS, span, "redundant guard");
    let name = cx.snippet(cx.pat_span(pat));
    // A field's short form needs its name.
    let is_short = cx.is_short_field(arm.pat, pat);
    let text = if is_short {
        format!("{name}: {text}")
    } else {
        text
    };
    let edits = vec![
        (cx.pat_span(pat), text),
        (whole.with_lo(whole.hi).with_hi(span.hi), String::new()),
    ];
    cx.lint(
        arm.body,
        finding.suggest_all("try", edits, Applicability::Maybe),
    );
}

/// Whether an expression could be written as a pattern.
fn can_be_pat(cx: &BodyCx<'_>, e: ExprId) -> bool {
    if cx.span(e).from_expansion() {
        return false;
    }
    match cx.kind(e) {
        ExprKind::Lit(lit) => !matches!(
            lit.kind,
            urc_syntax::token::LitKind::CStr | urc_syntax::token::LitKind::CStrRaw(_)
        ),
        ExprKind::Path(_) => {
            matches!(cx.path_res(e), Some(Res::Def(DefKind::Ctor(..), _)))
                && !matches!(cx.ty(e).kind(), Kind::FnDef(..))
        }
        ExprKind::Call(f, args) => {
            matches!(cx.path_res(*f), Some(Res::Def(DefKind::Ctor(..), _)))
                && args.iter().all(|&e| can_be_pat(cx, e))
        }
        ExprKind::Tuple(es) | ExprKind::Array(es) => es.iter().all(|&e| can_be_pat(cx, e)),
        ExprKind::AddrOf(BorrowKind::Ref, Mutability::Not, inner) => can_be_pat(cx, *inner),
        ExprKind::Unary(UnOp::Neg, inner) => cx.lit(*inner).is_some() && can_be_pat(cx, *inner),
        _ => false,
    }
}

/// `Some(x) => match x { A => …, _ => … }`
fn collapsible(
    cx: &BodyCx<'_>,
    arms: Option<&[Arm]>,
    pat: PatId,
    guard: Option<ExprId>,
    body: ExprId,
    els: Option<ExprId>,
) {
    if !cx.wants(COLLAPSIBLE_MATCH) {
        return;
    }
    let inner = cx.peel_stmt_block(body);
    if cx.span(inner).from_expansion() || matches!(cx.pat(pat), PatKind::Or(_)) {
        return;
    }
    if let (ExprKind::If { cond, els, .. }, Some(arms)) = (cx.kind(inner), arms) {
        let has_let = tree::any(cx.body, *cond, &mut |e| {
            matches!(cx.kind(e), ExprKind::Let { .. })
        });
        if !has_let {
            return into_guard(cx, arms, pat, inner, *cond, *els);
        }
    }
    let (scrutinee, inner_pat, inner_else) = match cx.kind(inner) {
        ExprKind::Match {
            scrutinee,
            arms,
            source: MatchSource::Normal,
        } => {
            let [a, b] = arms.as_slice() else { return };
            let is_wild = |arm: &Arm| arm.guard.is_none() && is_wild_like(cx, arm.pat);
            let (first, last) = if is_wild(b) { (a, b) } else { return };
            if first.guard.is_some() {
                return;
            }
            (*scrutinee, first.pat, Some(last.body))
        }
        ExprKind::If { cond, els, .. } => match cx.kind(*cond) {
            ExprKind::Let { pat, init } => (*init, *pat, *els),
            _ => return,
        },
        _ => return,
    };
    let mut value = scrutinee;
    while let ExprKind::Unary(UnOp::Deref, inner) | ExprKind::AddrOf(BorrowKind::Ref, _, inner) =
        cx.kind(value)
    {
        if cx.types.overloaded.contains_key(&value) {
            return;
        }
        value = *inner;
    }
    if matches!(cx.pat(inner_pat), PatKind::Or(_)) && !cx.msrv(1, 53) {
        return;
    }
    let Some(local) = cx.local(value) else { return };
    if !cx.bindings(pat).contains(&local) || matches!(cx.pat(pat), PatKind::Binding { .. }) {
        return;
    }
    // What's left over has to do the same in both.
    let outer_else = match arms {
        Some(arms) => {
            let Some(last) = arms
                .last()
                .filter(|arm| arms.len() >= 2 && arm.guard.is_none() && is_wild_like(cx, arm.pat))
            else {
                return;
            };
            Some(last.body)
        }
        None => els,
    };
    let is_same = match (inner_else, outer_else) {
        (None, None) => true,
        (Some(a), Some(b)) => cx.same(a, b) || is_nothing(cx, a) && is_nothing(cx, b),
        (Some(a), None) | (None, Some(a)) => is_nothing(cx, a),
    };
    let is_used =
        guard.is_some_and(|guard| cx.uses(guard, local)) || cx.count_uses(body, local) > 1;
    let by_ref = matches!(
        cx.pat(cx.body.local(local).pat),
        PatKind::Binding {
            mode: BindingMode::Ref { .. },
            ..
        }
    );
    if !is_same || is_used || by_ref || !is_simple_binding(cx, local) {
        return;
    }
    let what = if matches!(cx.kind(inner), ExprKind::Match { .. }) {
        "match"
    } else {
        "if let"
    };
    let outer = if arms.is_some() { "match" } else { "if let" };
    let finding = Finding::new(
        COLLAPSIBLE_MATCH,
        cx.span(inner),
        format!("this `{what}` can be collapsed into the outer `{outer}`"),
    );
    let finding = finding.note_at(
        cx.pat_span(cx.body.local(local).pat),
        "the outer pattern can be modified to include the inner pattern",
    );
    cx.lint(
        inner,
        finding.also(cx.pat_span(inner_pat), "with this pattern"),
    );
}

/// `Some(x) => { if x == 1 { … } }`
fn into_guard(
    cx: &BodyCx<'_>,
    arms: &[Arm],
    pat: PatId,
    inner: ExprId,
    cond: ExprId,
    els: Option<ExprId>,
) {
    let Some(at) = arms.iter().position(|arm| arm.pat == pat) else {
        return;
    };
    let is_wild = |arm: &&Arm| arm.guard.is_none() && matches!(cx.pat(arm.pat), PatKind::Wild);
    let Some(last) = arms.last().filter(is_wild) else {
        return;
    };
    let is_same = match els {
        Some(els) => cx.same(els, last.body) || is_nothing(cx, els) && is_nothing(cx, last.body),
        None => is_nothing(cx, last.body),
    };
    // A guard only looks at what's bound.
    let moves = tree::any(cx.body, cond, &mut |e| {
        cx.local(e).is_some() && !cx.is_copy(cx.ty(e)) && !matches!(cx.role(e), Role::Operand | Role::Receiver)
            // Nor should it change anything.
            || matches!(cx.ty_adjusted(e).kind(), Kind::Ref(_, Mutability::Mut))
    });
    // An arm between them could take what the guard refuses.
    if at + 2 != arms.len() || cx.is_none(cx.peel_blocks(last.body)) || !is_same || moves {
        return;
    }
    if cx
        .bindings(pat)
        .iter()
        .any(|&local| cx.uses_mutably(cond, local))
        || cx.span(cond).from_expansion()
    {
        return;
    }
    let finding = Finding::new(
        COLLAPSIBLE_MATCH,
        cx.span(inner),
        "this `if` can be collapsed into the outer `match`",
    );
    cx.lint(
        inner,
        finding.help("move the condition to a guard of the arm"),
    );
}

fn is_simple_binding(cx: &BodyCx<'_>, local: LocalId) -> bool {
    matches!(
        cx.pat(cx.body.local(local).pat),
        PatKind::Binding { sub: None, .. }
    )
}

/// `_`, or `None` and the like: patterns that stand for the rest.
fn is_wild_like(cx: &BodyCx<'_>, p: PatId) -> bool {
    match cx.pat(p) {
        PatKind::Wild => true,
        PatKind::Path(path) => cx.variant(path) == Some("None"),
        PatKind::Binding {
            local, sub: None, ..
        } => cx.body.local(*local).name.as_str().starts_with('_'),
        _ => false,
    }
}

/// `match x { None => None, Some(ref v) => Some(v) }`
fn as_ref(cx: &BodyCx<'_>, e: ExprId, scrutinee: ExprId, a: &Arm, b: &Arm) {
    if !cx.wants(MATCH_AS_REF) || !cx.is(cx.ty(scrutinee), "Option") {
        return;
    }
    let is_none =
        |arm: &Arm| cx.unit_pat(arm.pat) == Some("None") && cx.is_none(cx.peel_blocks(arm.body));
    let some = match (is_none(a), is_none(b)) {
        (true, false) => b,
        (false, true) => a,
        _ => return,
    };
    let (Some(("Some", pat)), Some(("Some", value))) = (
        cx.wrapped_pat(some.pat),
        cx.wrapped(cx.peel_blocks(some.body)),
    ) else {
        return;
    };
    let Some((local, BindingMode::Ref { mutable })) = cx.binding(pat) else {
        return;
    };
    if cx.local(value) != Some(local) {
        return;
    }
    let method = if mutable { "as_mut" } else { "as_ref" };
    let mut text = format!(
        "{}.{method}()",
        cx.text_at(scrutinee, Prec::Postfix, cx.span(e))
    );
    if cx.is_adjusted(value) {
        text += ".map(|x| x as _)";
    }
    let message = format!("use `{method}()` instead");
    cx.replace(MATCH_AS_REF, e, &message, "try", text);
}

/// Two cases of an `Option` or a `Result`: methods do that.
fn two(
    cx: &BodyCx<'_>,
    e: ExprId,
    scrutinee: ExprId,
    some: (PatId, ExprId),
    none: (Option<PatId>, ExprId),
) {
    let Some(ty) = cx.std_ty(cx.peel_refs(cx.ty(scrutinee))) else {
        return;
    };
    let rest_fits = |names: &str| match none.0 {
        None => true,
        Some(p) => match cx.pat(p) {
            PatKind::Wild => true,
            PatKind::Path(_) => cx.unit_pat(p) == Some(names),
            PatKind::TupleStruct { pats, .. } => {
                cx.wrapped_pat(p).is_some_and(|(name, _)| name == names)
                    && pats.iter().all(|&p| matches!(cx.pat(p), PatKind::Wild))
            }
            _ => false,
        },
    };
    let mut pat = some.0;
    let mut depth = 0;
    while let PatKind::Ref(inner, _) = cx.pat(pat) {
        pat = *inner;
        depth += 1;
    }
    let Some((name, inner)) = cx.wrapped_pat(pat) else {
        return;
    };
    let none_body = cx.peel_blocks(none.1);
    let is_result = ty == "Result";
    if ty == "Option" && name == "Some" && rest_fits("None") {
        if cx.is_none(none_body) && !cx.span(none_body).from_expansion() {
            manual_map(cx, e, scrutinee, inner, some.1, depth);
        }
    }
    if is_result && (name == "Ok" && rest_fits("Err") || name == "Err" && rest_fits("Ok")) {
        ok_err(cx, e, scrutinee, name, inner, some.1, none_body);
    }
    if (ty == "Option" && name == "Some" && rest_fits("None"))
        || (is_result && name == "Ok" && rest_fits("Err"))
    {
        unwrap_or(cx, e, scrutinee, ty, inner, some.1, none.1);
    }
}

fn ok_err(
    cx: &BodyCx<'_>,
    e: ExprId,
    scrutinee: ExprId,
    name: &str,
    inner: PatId,
    some: ExprId,
    none: ExprId,
) {
    if !cx.wants(MANUAL_OK_ERR) || !cx.is_none(none) || !cx.is(cx.ty(scrutinee), "Result") {
        return;
    }
    let Some(("Some", value)) = cx.wrapped(cx.peel_blocks(some)) else {
        return;
    };
    let Some((local, BindingMode::Value { .. })) = cx.binding(inner) else {
        return;
    };
    if cx.local(value) != Some(local) || cx.is_adjusted(value) || cx.span(value).from_expansion() {
        return;
    }
    let method = if name == "Ok" { "ok" } else { "err" };
    let mut text = format!(
        "{}.{method}()",
        cx.text_at(scrutinee, Prec::Postfix, cx.span(e))
    );
    if is_else(cx, e) {
        text = format!("{{ {text} }}");
    }
    let message = format!("manual implementation of `{method}`");
    cx.replace(MANUAL_OK_ERR, e, &message, "replace with", text);
}

/// `match x { Some(y) => y, None => z }`
fn unwrap_or(
    cx: &BodyCx<'_>,
    e: ExprId,
    scrutinee: ExprId,
    ty: &str,
    inner: PatId,
    some: ExprId,
    none: ExprId,
) {
    if !cx.wants(MANUAL_UNWRAP_OR) && !cx.wants(MANUAL_UNWRAP_OR_DEFAULT) {
        return;
    }
    let Some((local, BindingMode::Value { .. })) = cx.binding(inner) else {
        return;
    };
    let given = cx.peel_blocks(some);
    if cx.local(given) != Some(local)
        || cx.is_adjusted(given)
        || cx.is_adjusted(none)
        || cx.ty(given) != cx.ty(e)
        || cx.hangs_on_use(scrutinee)
        || super::question::is_used_later(cx, e, scrutinee)
        || !cx.is(
            cx.ty(scrutinee),
            if ty == "Option" { "Option" } else { "Result" },
        )
        || diverges(cx, none)
        || cx.span(none).from_expansion()
        || cx.in_const(e)
    {
        return;
    }
    let value = cx.peel_blocks(none);
    let span = cx.span(e);
    let base = cx.text_at(scrutinee, Prec::Postfix, span);
    let wrap = |text: String| {
        if is_else(cx, e) {
            format!("{{ {text} }}")
        } else {
            text
        }
    };
    if cx.is_on(e, MANUAL_UNWRAP_OR_DEFAULT)
        && super::methods::option::is_default(cx, value)
        && cx.implements(cx.ty(value), "Default")
    {
        let message = match cx.kind(e) {
            ExprKind::Match { .. } => "match can be simplified with `.unwrap_or_default()`",
            _ => "if let can be simplified with `.unwrap_or_default()`",
        };
        if ty == "Option" || cx.msrv(1, 16) {
            cx.replace(
                MANUAL_UNWRAP_OR_DEFAULT,
                e,
                message,
                "replace it with",
                wrap(format!("{base}.unwrap_or_default()")),
            );
        }
        return;
    }
    if !matches!(cx.kind(value), ExprKind::Block(..))
        && cx.is_constant(value)
        && !cx.text_in(value, span).contains('\n')
    {
        let message = format!("this pattern reimplements `{ty}::unwrap_or`");
        let text = wrap(format!("{base}.unwrap_or({})", cx.text_in(value, span)));
        cx.replace(MANUAL_UNWRAP_OR, e, &message, "replace with", text);
    }
}

/// `match x { Some(y) => Some(f(y)), None => None }`
fn manual_map(
    cx: &BodyCx<'_>,
    e: ExprId,
    scrutinee: ExprId,
    inner: PatId,
    some: ExprId,
    depth: u32,
) {
    if !cx.wants(MANUAL_MAP) && !cx.wants(MANUAL_FILTER) || cx.in_const(e) {
        return;
    }
    let ty = cx.ty(scrutinee);
    // Drop order and what's borrowed can't change.
    if cx.can_leave(some) || cx.has_significant_drop(cx.peel_refs(ty)) {
        return;
    }
    let span = cx.span(e);
    let body = cx.peel_blocks(some);
    let has_refs = cx.bindings(inner).len() > 1
        && (cx.bindings(inner).iter()).any(|&local| {
            matches!(
                cx.pat(cx.body.local(local).pat),
                PatKind::Binding {
                    mode: BindingMode::Ref { .. },
                    ..
                }
            )
        });
    if cx.is_macro(body) || cx.is_adjusted(some) || has_refs {
        return;
    }
    let binding = cx.binding(inner);
    if let ExprKind::If {
        cond,
        then,
        els: Some(els),
    } = cx.kind(body)
        && let Some((local, BindingMode::Value { .. })) = binding
        && cx.wants(MANUAL_FILTER)
        && depth == 0
    {
        let gives = |e: ExprId| matches!(cx.wrapped(cx.peel_blocks(e)), Some(("Some", value)) if cx.local(value) == Some(local) && !cx.is_adjusted(value));
        let is_none = |e: ExprId| cx.is_none(cx.peel_blocks(e));
        let keep = match (gives(*then) && is_none(*els), gives(*els) && is_none(*then)) {
            (true, _) => true,
            (_, true) => false,
            _ => return,
        };
        if matches!(ty.kind(), Kind::Ref(..)) || cx.uses_mutably(*cond, local) {
            return;
        }
        let has_let = tree::any(cx.body, *cond, &mut |e| {
            matches!(cx.kind(e), ExprKind::Let { .. })
        });
        if has_let {
            return;
        }
        let name = cx.body.local(local).name.as_str();
        let amp = if cx.is_copy(cx.ty(value_of(cx, *cond, local).unwrap_or(*cond))) {
            "&"
        } else {
            ""
        };
        let cond = if keep {
            cx.text_in(*cond, span).to_owned()
        } else {
            cx.negated(*cond, span)
        };
        let text = format!(
            "{}.filter(|{amp}{name}| {cond})",
            cx.text_at(scrutinee, Prec::Postfix, span)
        );
        cx.replace_maybe(
            MANUAL_FILTER,
            e,
            "manual implementation of `Option::filter`",
            "try",
            text,
        );
        return;
    }
    if !cx.wants(MANUAL_MAP) {
        return;
    }
    let (value, is_block) = match cx.kind(some) {
        ExprKind::Block(block, None) if !block.stmts.is_empty() => {
            match block.tail.and_then(|tail| cx.wrapped(tail)) {
                Some(("Some", value)) => (value, true),
                _ => return,
            }
        }
        _ => match cx.wrapped(body) {
            Some(("Some", value)) => (value, false),
            _ => return,
        },
    };
    if cx.span(value).from_expansion() && cx.is_macro(value) && is_block || diverges(cx, value) {
        return;
    }
    // Another lint's.
    if binding.is_some_and(|(local, _)| cx.local(value) == Some(local)) {
        return;
    }
    let is_ref = matches!(ty.kind(), Kind::Ref(..));
    let mode = binding.map(|(_, mode)| mode);
    let by_ref = match (is_ref, mode) {
        (true, _) if depth == 0 => match ty.kind() {
            Kind::Ref(_, Mutability::Mut) => ".as_mut()",
            _ => ".as_ref()",
        },
        (_, Some(BindingMode::Ref { mutable: true })) => ".as_mut()",
        (_, Some(BindingMode::Ref { mutable: false })) => ".as_ref()",
        _ => "",
    };
    // A closure takes what a `match` only looks at.
    let takes_field = tree::any(cx.body, value, &mut |e| match cx.kind(e) {
        ExprKind::Field(base, _) => cx.local(*base).is_some_and(|base_local| {
            !cx.bindings(inner).contains(&base_local)
                && !matches!(cx.ty(*base).kind(), Kind::Ref(..))
                && !cx.is_copy(cx.ty(*base))
        }),
        _ => false,
    });
    if takes_field || cx.has_coercion(value) || cx.ty(value).is_unit() {
        return;
    }
    if captures_scrutinee(cx, scrutinee, value) || cx.is_refutable(inner) {
        return;
    }
    let base = match by_ref {
        "" => scrutinee,
        _ => cx.peel_refs_of(scrutinee),
    };
    let base = cx.text_at(base, Prec::Postfix, span);
    let pat = match binding {
        Some((local, _)) => {
            let mutable = if cx.body.local(local).mutable && by_ref.is_empty() {
                "mut "
            } else {
                ""
            };
            format!("{mutable}{}", cx.body.local(local).name.as_str())
        }
        None => cx.snippet(cx.pat_span(inner)).to_owned(),
    };
    let finding = Finding::new(MANUAL_MAP, span, "manual implementation of `Option::map`");
    if is_block {
        cx.lint(e, finding);
        return;
    }
    let amp = if depth > 0 { "&" } else { "" };
    let f = match (cx.kind(value), binding) {
        (ExprKind::Call(f, args), Some((local, _)))
            if args.len() == 1
                && cx.local(args[0]) == Some(local)
                && !cx.is_adjusted(args[0])
                && cx.path_def(*f).is_some()
                && !cx.is_unsafe_fn(*f) =>
        {
            cx.text_in(*f, span).to_owned()
        }
        _ => format!("|{amp}{pat}| {}", cx.text_in(value, span)),
    };
    let mut text = format!("{base}{by_ref}.map({f})");
    if is_else(cx, e) {
        text = format!("{{ {text} }}");
    }
    cx.lint(e, finding.suggest("try", span, text, Applicability::Exact));
}

fn value_of(cx: &BodyCx<'_>, e: ExprId, local: LocalId) -> Option<ExprId> {
    let mut found = None;
    tree::any(cx.body, e, &mut |e| {
        if cx.local(e) == Some(local) {
            found = Some(e);
        }
        found.is_some()
    });
    found
}

/// Whether the closure would use what the method is called on.
fn captures_scrutinee(cx: &BodyCx<'_>, scrutinee: ExprId, value: ExprId) -> bool {
    let mut locals = Vec::new();
    tree::any(cx.body, scrutinee, &mut |e| {
        locals.extend(cx.local(e));
        false
    });
    locals.into_iter().any(|local| cx.uses(value, local))
}

/// `if let A = x` where `x == A` does it.
fn equatable(cx: &BodyCx<'_>, e: ExprId, pat: PatId, init: ExprId) {
    if !cx.wants(EQUATABLE_IF_LET) || !is_value_pat(cx, pat) {
        return;
    }
    let ty = cx.ty(init);
    if !cx
        .std_trait("PartialEq")
        .is_some_and(|eq| cx.holds(eq, ty, &[ty]))
        || cx.in_const(e)
    {
        return;
    }
    if matches!(cx.pat(pat), PatKind::Lit(lit) if cx.ty(*lit) != ty) {
        return;
    }
    let span = cx.span(e);
    let text = format!(
        "{} == {}",
        cx.text_at(init, Prec::BitOr, span),
        cx.snippet(cx.pat_span(pat))
    );
    cx.replace(
        EQUATABLE_IF_LET,
        e,
        "this pattern matching can be expressed using equality",
        "try",
        text,
    );
}

fn is_value_pat(cx: &BodyCx<'_>, p: PatId) -> bool {
    match cx.pat(p) {
        PatKind::Lit(_) | PatKind::Path(_) => true,
        PatKind::TupleStruct {
            pats, rest: None, ..
        }
        | PatKind::Tuple { pats, rest: None } => pats.iter().all(|&p| is_value_pat(cx, p)),
        PatKind::Ref(p, _) => is_value_pat(cx, *p),
        _ => false,
    }
}

/// `if let Some(x) = y { x + 1 } else { 5 }`
fn option_if_let(cx: &BodyCx<'_>, e: ExprId, pat: PatId, init: ExprId, then: ExprId, els: ExprId) {
    if !cx.wants(OPTION_IF_LET_ELSE) || is_else(cx, e) || cx.in_const(e) || cx.ty(e).is_unit() {
        return;
    }
    let is_option = cx.is(cx.ty(init), "Option");
    let Some(("Some", inner)) = cx.wrapped_pat(pat) else {
        return;
    };
    let Some((local, BindingMode::Value { .. })) = cx.binding(inner) else {
        return;
    };
    let single = |e: ExprId| match cx.kind(e) {
        ExprKind::Block(block, None) if block.stmts.is_empty() => block.tail,
        _ => None,
    };
    let (Some(value), Some(other)) = (single(then), single(els)) else {
        return;
    };
    let is_chain = |e: ExprId| matches!(cx.kind(e), ExprKind::If { .. } | ExprKind::Match { .. });
    if !is_option
        || is_chain(value)
        || is_chain(other)
        || cx.is_none(other)
        || cx.can_leave(then)
        || cx.can_leave(els)
        || cx.is_adjusted(value)
        || cx.is_adjusted(other)
        || cx.bool_lit(value).is_some()
        || cx.local(value) == Some(local)
        || captures_scrutinee(cx, init, value)
        || captures_scrutinee(cx, init, other)
    {
        return;
    }
    let span = cx.span(e);
    let (method, first) = match cx.is_pure(other) {
        true => ("map_or", cx.text_in(other, span).to_owned()),
        false => ("map_or_else", format!("|| {}", cx.text_in(other, span))),
    };
    let mutable = if cx.body.local(local).mutable {
        "mut "
    } else {
        ""
    };
    let text = format!(
        "{}.{method}({first}, |{mutable}{}| {})",
        cx.text_at(init, Prec::Postfix, span),
        cx.body.local(local).name.as_str(),
        cx.text_in(value, span)
    );
    let message = format!("use Option::{method} instead of an if let/else");
    cx.replace_maybe(OPTION_IF_LET_ELSE, e, &message, "try", text);
}
