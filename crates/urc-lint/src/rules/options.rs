//! Options and results. After clippy's `unwrap`, `match_result_ok`, `needless_question_mark`,
//! `option_env_unwrap`, `unnecessary_map_on_constructor`, `returns::
//! needless_return_with_question_mark` and `methods::{map_or_identity, manual_ok_or,
//! manual_option_zip, option_zip_none, unnecessary_option_map_or_else, obfuscated_if_else,
//! unnecessary_first_then_check, unnecessary_get_then_check, unnecessary_fallible_conversions}`.

use super::methods::strings::macro_name;
use crate::cx::{BodyCx, Method, Prec};
use crate::diag::{Applicability, Finding};
use crate::lint::*;
use crate::tree::{Role, SpanExt, any};
use urc_hir::*;
use urc_ty::{Ty as Type, TyKind as Kind};

pub fn method(cx: &BodyCx<'_>, e: ExprId) {
    let (Some(name), Some(m)) = (cx.std_call(e), cx.method(e)) else {
        return;
    };
    match name {
        "Option::map_or" | "Result::map_or" => map_or(cx, e, m, name),
        "Option::map_or_else" | "Result::map_or_else" => {
            if name.starts_with("Option") && cx.is_identity(m.args[1]) {
                let message = "unused \"map closure\" when calling `Option::map_or_else` value";
                let receiver = cx.text_at(m.receiver, Prec::Postfix, cx.span(e));
                let text = format!(
                    "{receiver}.unwrap_or_else({})",
                    cx.text_in(m.args[0], cx.span(e))
                );
                cx.replace(
                    UNNECESSARY_OPTION_MAP_OR_ELSE,
                    e,
                    message,
                    "consider using `unwrap_or_else`",
                    text,
                );
            }
        }
        "Option::and_then" => zip(cx, e, m),
        "Option::zip" => {
            for side in [m.receiver, m.args[0]] {
                if cx.is_none(side) && !cx.span(side).from_expansion() {
                    let message = "calling `.zip()` on an `Option` where one side is `None` always returns `None`";
                    let finding = Finding::new(OPTION_ZIP_NONE, cx.span(e), message);
                    cx.lint(
                        e,
                        finding.suggest(
                            "use `None` directly",
                            cx.span(e),
                            "None",
                            Applicability::Maybe,
                        ),
                    );
                    break;
                }
            }
        }
        "Option::map" | "Result::map" | "Result::map_err" => on_constructor(cx, e, m),
        "Option::unwrap_or" | "Option::unwrap_or_else" | "Option::unwrap_or_default" => {
            if_else(cx, e, m)
        }
        "Option::is_some" | "Option::is_none" => check(cx, e, m, name == "Option::is_some"),
        "Option::unwrap" | "Option::expect" | "Result::unwrap" | "Result::expect" => {
            env(cx, e, m);
            fallible(cx, e, m.receiver);
        }
        "TryInto::try_into" => fallible(cx, e, e),
        _ => {}
    }
}

pub fn call(cx: &BodyCx<'_>, e: ExprId) {
    if matches!(
        cx.std_call(e),
        Some("TryInto::try_into" | "TryFrom::try_from")
    ) {
        fallible(cx, e, e);
    }
}

fn map_or(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>, name: &str) {
    let span = cx.span(e);
    let (default, f) = (m.args[0], m.args[1]);
    if cx.is_identity(f) && !super::methods::option::is_typed(cx, f) {
        let message = format!("unused \"map closure\" when calling `{name}` value");
        let receiver = cx.text_at(m.receiver, Prec::Postfix, span);
        let text = format!("{receiver}.unwrap_or({})", cx.text_in(default, span));
        cx.replace(
            MAP_OR_IDENTITY,
            e,
            &message,
            "consider using `unwrap_or`",
            text,
        );
        return;
    }
    let is_ok = matches!(
        cx.path_def(f).and_then(|def| cx.std_name(def)),
        Some("Result::Ok")
    ) || cx.closure1(f).is_some_and(|(pat, body)| {
        let wrapped = cx
            .wrapped(cx.peel_blocks(body))
            .filter(|(name, _)| *name == "Ok");
        wrapped.is_some_and(|(_, inner)| {
            cx.pat_local(pat).is_some() && cx.local(inner) == cx.pat_local(pat)
        })
    });
    if name.starts_with("Option")
        && is_ok
        && let Some(("Err", error)) = cx.wrapped(default)
    {
        let receiver = cx.text_at(m.receiver, Prec::Postfix, span);
        let text = format!("{receiver}.ok_or({})", cx.text_in(error, span));
        cx.replace(
            MANUAL_OK_OR,
            e,
            "this pattern reimplements `Option::ok_or`",
            "replace with",
            text,
        );
    }
}

/// `a.and_then(|a| b.map(|b| (a, b)))`
fn zip(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    if !cx.wants(MANUAL_OPTION_ZIP) {
        return;
    }
    let Some((first, body)) = cx.closure1(m.args[0]) else {
        return;
    };
    let body = cx.peel_blocks(body);
    let Some(map) = cx.std_method(body, "Option::map") else {
        return;
    };
    let Some((second, pair)) = cx.closure1(map.args[0]) else {
        return;
    };
    let ExprKind::Tuple(parts) = cx.kind(cx.peel_blocks(pair)) else {
        return;
    };
    let (Some(a), Some(b)) = (cx.pat_local(first), cx.pat_local(second)) else {
        return;
    };
    let &[x, y] = parts.as_slice() else { return };
    if cx.uses(map.receiver, a) || cx.is_adjusted(x) || cx.is_adjusted(y) {
        return;
    }
    let (left, right) = match (cx.local(x), cx.local(y)) {
        (Some(x), Some(y)) if (x, y) == (a, b) => (m.receiver, map.receiver),
        (Some(x), Some(y)) if (x, y) == (b, a) => (map.receiver, m.receiver),
        _ => return,
    };
    // What the closure would have run only sometimes.
    if !cx.is_pure(map.receiver) {
        return;
    }
    let span = cx.span(e);
    let text = format!(
        "{}.zip({})",
        cx.text_at(left, Prec::Postfix, span),
        cx.text_in(right, span)
    );
    cx.replace(
        MANUAL_OPTION_ZIP,
        e,
        "manual implementation of `Option::zip`",
        "use",
        text,
    );
}

/// `Some(x).map(f)`
fn on_constructor(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    let Some((name, inner)) = cx.wrapped(m.receiver) else {
        return;
    };
    let is_mapped = matches!((name, m.name), ("Some" | "Ok", "map") | ("Err", "map_err"));
    let f = m.args[0];
    if !is_mapped
        || !matches!(cx.kind(f), ExprKind::Path(_))
        || cx.span(e).from_expansion()
        || cx.span(inner).from_expansion()
        || cx.span(f).from_expansion()
    {
        return;
    }
    let ExprKind::Call(ctor, _) = cx.kind(m.receiver) else {
        return;
    };
    let ctor = cx.text(*ctor);
    let message = format!("unnecessary `{}` on constructor `{ctor}(_)`", m.name);
    let text = format!("{ctor}({}({}))", cx.text(f), cx.text(inner));
    cx.replace(UNNECESSARY_MAP_ON_CONSTRUCTOR, e, &message, "try", text);
}

/// `x.then_some(1).unwrap_or(2)`
fn if_else(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    if !cx.wants(OBFUSCATED_IF_ELSE) || cx.span(e).from_expansion() {
        return;
    }
    let span = cx.span(e);
    let Some(then) = cx.method(m.receiver) else {
        return;
    };
    let value = match cx.std_call(m.receiver) {
        Some("bool::then_some") => then.args[0],
        Some("bool::then") => match cx.closure0(then.args[0]) {
            Some(body) => body,
            None => return,
        },
        _ => return,
    };
    let is_lazy = then.name == "then";
    let has_effects = |e: ExprId| !cx.is_pure(e);
    let other = match m.name {
        "unwrap_or" => {
            let other = m.args[0];
            // They were both run.
            if has_effects(other) && cx.role(e) != (Role::Stmt { semi: true })
                || !is_lazy && has_effects(value) && cx.role(e) != (Role::Stmt { semi: true })
            {
                return;
            }
            cx.text_in(other, span).to_owned()
        }
        "unwrap_or_else" => match cx.closure0(m.args[0]) {
            Some(body) => cx.text_in(body, span).to_owned(),
            None => match cx.kind(m.args[0]) {
                ExprKind::Path(_) => format!("{}()", cx.text_in(m.args[0], span)),
                _ => return,
            },
        },
        _ => "Default::default()".to_owned(),
    };
    let block = |text: &str| match text.starts_with('{') && text.ends_with('}') {
        true => text.to_owned(),
        false => format!("{{ {text} }}"),
    };
    let text = format!(
        "if {} {} else {}",
        cx.text_in(then.receiver, span),
        block(cx.text_in(value, span)),
        block(&other)
    );
    // It would be read as a statement.
    let is_left = matches!(cx.role(e), Role::Left | Role::Receiver)
        || cx.role(e) == Role::Operand
            && !matches!(
                cx.parent(e).map(|p| cx.kind(p)),
                Some(ExprKind::Unary(..) | ExprKind::Cast(..))
            );
    let text = if is_left { format!("({text})") } else { text };
    let message = "this method chain can be written more clearly with `if .. else ..`";
    cx.replace(OBFUSCATED_IF_ELSE, e, message, "try", text);
}

/// `v.first().is_some()`, `map.get("a").is_none()`
fn check(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>, is_some: bool) {
    let Some(get) = cx.method(m.receiver) else {
        return;
    };
    let span = cx.span(e);
    if span.from_expansion() {
        return;
    }
    let receiver = cx.text_at(get.receiver, Prec::Postfix, span);
    match cx.std_call(m.receiver) {
        Some("slice::first") => {
            let (not, what) = if is_some {
                ("!", "is not empty")
            } else {
                ("", "is empty")
            };
            let used = cx.snippet(span.with_lo(get.name_span.lo));
            let message = format!("unnecessary use of `{used}` to check if slice {what}");
            cx.replace(
                UNNECESSARY_FIRST_THEN_CHECK,
                e,
                &message,
                "replace this with",
                format!("{not}{receiver}.is_empty()"),
            );
        }
        Some(name @ ("HashSet::get" | "HashMap::get" | "BTreeSet::get" | "BTreeMap::get")) => {
            let contains = if name.contains("Map") {
                "contains_key"
            } else {
                "contains"
            };
            let used = cx.snippet(span.with_lo(get.name_span.lo));
            let turbofish = cx.snippet(
                get.name_span
                    .with_lo(get.name_span.hi)
                    .with_hi(cx.span(get.args[0]).lo),
            );
            let turbofish = turbofish.trim_end().trim_end_matches('(');
            let not = if is_some { "" } else { "!" };
            let message = format!("unnecessary use of `{used}`");
            let text = format!(
                "{not}{receiver}.{contains}{turbofish}({})",
                cx.text_in(get.args[0], span)
            );
            cx.replace(
                UNNECESSARY_GET_THEN_CHECK,
                e,
                &message,
                "replace it with",
                text,
            );
        }
        _ => {}
    }
}

fn env(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    if macro_name(cx, m.receiver) == Some("option_env") && matches!(m.name, "unwrap" | "expect") {
        let message =
            "this will panic at run-time if the environment variable doesn't exist at compile-time";
        let finding = Finding::new(OPTION_ENV_UNWRAP, cx.span(e), message);
        cx.lint(e, finding.help("consider using the `env!` macro instead"));
    }
}

/// `0i32.try_into().unwrap()`
fn fallible(cx: &BodyCx<'_>, e: ExprId, of: ExprId) {
    if !cx.wants(UNNECESSARY_FALLIBLE_CONVERSIONS) || cx.span(e).from_expansion() {
        return;
    }
    let is_macro = |e: ExprId| cx.span(e).from_expansion();
    let is_unwrapped = |e: ExprId| {
        cx.parent(e).is_some_and(|p| {
            matches!(cx.std_call(p), Some("Result::unwrap" | "Result::expect"))
                && cx.role(e) == Role::Receiver
        })
    };
    if e == of && is_unwrapped(e) {
        return;
    }
    let Some((target, error)) = super::methods::option::result_types(cx, of) else {
        return;
    };
    let Some(name @ ("TryInto::try_into" | "TryFrom::try_from")) = cx.std_call(of) else {
        return;
    };
    let (source, span, new) = match cx.kind(of) {
        ExprKind::MethodCall {
            receiver, segment, ..
        } => {
            if is_macro(*receiver) {
                return;
            }
            (
                cx.ty(*receiver),
                segment.ident.span.with_hi(cx.span(e).hi),
                "into()".to_owned(),
            )
        }
        ExprKind::Call(f, args) => {
            let text = cx.text(*f);
            let new = match name {
                "TryFrom::try_from" => text.replace("TryFrom", "From").replace("try_from", "from"),
                _ => text.replace("TryInto", "Into").replace("try_into", "into"),
            };
            (
                cx.ty(args[0]),
                cx.span(e),
                format!("{new}({})", cx.text(args[0])),
            )
        }
        _ => return,
    };
    let Some(from) = cx.std_trait("From") else {
        return;
    };
    if !cx.is(error, "Infallible")
        || source.has_params()
        || target.has_params()
        || !cx.holds(from, target, &[source])
    {
        return;
    }
    let message = "use of a fallible conversion when an infallible one could be used";
    let finding = Finding::new(UNNECESSARY_FALLIBLE_CONVERSIONS, span, message);
    let finding = finding.note(format!("converting `{source}` to `{target}` cannot fail"));
    cx.lint(
        e,
        finding.suggest(
            "use",
            span,
            new,
            if e == of {
                Applicability::Maybe
            } else {
                Applicability::Exact
            },
        ),
    );
}

/// `if let Some(x) = y.ok()`
pub fn let_ok(cx: &BodyCx<'_>, e: ExprId, pat: PatId, init: ExprId) {
    let Some(("Some", inner)) = cx.wrapped_pat(pat) else {
        return;
    };
    let Some(m) = cx
        .std_method(init, "Result::ok")
        .filter(|_| !cx.span(init).from_expansion())
    else {
        return;
    };
    let Some(parent) = cx.parent(e) else { return };
    // It's run again and again.
    let is_looped = cx
        .around(parent)
        .take(3)
        .any(|up| cx.while_loop(up).is_some_and(|(cond, _)| cond == e));
    if is_looped && cx.path_res(m.receiver).is_some()
        || !matches!(cx.kind(parent), ExprKind::If { cond, .. } if *cond == e)
    {
        return;
    }
    let bound = cx.snippet(cx.pat_span(inner));
    let span = cx.span(e);
    let edits = vec![
        (cx.pat_span(pat), format!("Ok({bound})")),
        (cx.span(init).with_lo(cx.span(m.receiver).hi), String::new()),
    ];
    let finding = Finding::new(
        MATCH_RESULT_OK,
        span,
        "matching on `Some` with `ok()` is redundant",
    );
    let help = format!("consider matching on `Ok({bound})` and removing the call to `ok` instead");
    cx.lint(e, finding.suggest_all(help, edits, Applicability::Exact));
}

/// `Some(x?)` as the value of a function
pub fn returned(cx: &BodyCx<'_>, e: ExprId) {
    if !cx.wants(NEEDLESS_QUESTION_MARK) {
        return;
    }
    let e = match cx.kind(e) {
        ExprKind::Block(block, None) => match block.tail {
            Some(tail) => return returned(cx, tail),
            _ => return,
        },
        _ => e,
    };
    let Some((name @ ("Some" | "Ok"), inner)) = cx.wrapped(e) else {
        return;
    };
    let Some(tried) = cx.tried(inner) else { return };
    if cx.ty(tried) != cx.ty(e) || cx.is_adjusted(inner) || cx.span(tried).ctxt != cx.span(e).ctxt {
        return;
    }
    let span = cx.span(e);
    let (from, to) = (cx.span_in(tried, span), span);
    if from.is_dummy() || to.from_expansion() && from.ctxt != to.ctxt {
        return;
    }
    let edits = vec![
        (to.with_hi(from.lo), String::new()),
        (to.with_lo(from.hi), String::new()),
    ];
    let finding = Finding::new(
        NEEDLESS_QUESTION_MARK,
        span,
        format!("enclosing `{name}` and `?` operator are unneeded"),
    );
    let help = format!("remove the enclosing `{name}` and `?` operator");
    cx.lint(e, finding.suggest_all(help, edits, Applicability::Exact));
}

pub fn body(cx: &BodyCx<'_>) {
    if cx.body.kind == BodyKind::Fn {
        returned(cx, cx.body.value);
    }
    cx.body
        .closures
        .iter()
        .for_each(|closure| returned(cx, closure.body));
}

/// `return Err(())?;`
pub fn statement(cx: &BodyCx<'_>, stmt: &Stmt) {
    let StmtKind::Expr(e) = stmt.kind else { return };
    let ExprKind::Return(Some(value)) = cx.kind(e) else {
        return;
    };
    if !stmt.semi || cx.body.kind != BodyKind::Fn || cx.span(e).from_expansion() {
        return;
    }
    let Some(tried) = cx.tried(*value) else {
        return;
    };
    let Some(("Err", _)) = cx.wrapped(tried) else {
        return;
    };
    // The last statement of a function has to return.
    let is_last = match cx.kind(cx.body.value) {
        ExprKind::Block(block, _) => match block.stmts.last() {
            Some(last) => last.span == stmt.span && block.tail.is_none(),
            None => false,
        },
        _ => true,
    };
    // Neither has a `let … else`, nor a block that has a value otherwise.
    let is_unit = cx.parent(e).is_some_and(|block| cx.ty(block) == Type::UNIT);
    let ends_block = cx.parent(e).is_some_and(|block| {
        matches!(cx.kind(block), ExprKind::Block(block, _) if block.tail.is_none() && block.stmts.last().is_some_and(|last| last.span == stmt.span))
    });
    let is_then = cx
        .parent(e)
        .and_then(|block| cx.parent(block))
        .is_some_and(|parent| matches!(cx.kind(parent), ExprKind::If { els: None, .. }));
    if is_last || ends_block && !is_unit && !is_then {
        return;
    }
    let span = cx.span(e).with_hi(cx.span(*value).lo);
    let finding = Finding::new(
        NEEDLESS_RETURN_WITH_QUESTION_MARK,
        span,
        "unneeded `return` statement with `?` operator",
    );
    cx.lint(
        e,
        finding.suggest("remove it", span, "", Applicability::Exact),
    );
}

struct Known {
    place: ExprId,
    check: ExprId,
    is_there: bool,
    is_all: bool,
}

/// What a condition says about variables, if it's `true` or `false`.
fn known(cx: &BodyCx<'_>, cond: ExprId, is_true: bool, is_all: bool, out: &mut Vec<Known>) {
    match cx.kind(cond) {
        ExprKind::Binary(BinOpKind::And | BinOpKind::BitAnd, a, b) if is_true => {
            known(cx, *a, is_true, false, out);
            known(cx, *b, is_true, false, out);
        }
        ExprKind::Binary(BinOpKind::Or | BinOpKind::BitOr, a, b) if !is_true => {
            known(cx, *a, is_true, false, out);
            known(cx, *b, is_true, false, out);
        }
        ExprKind::Unary(UnOp::Not, inner) => known(cx, *inner, !is_true, false, out),
        ExprKind::MethodCall { receiver, .. } => {
            let is_there = match cx.std_call(cond) {
                Some("Option::is_some" | "Result::is_ok") => is_true,
                Some("Option::is_none" | "Result::is_err") => !is_true,
                _ => return,
            };
            let mut root = *receiver;
            while let ExprKind::Field(of, _) = cx.kind(root) {
                if cx.is_adjusted(*of) {
                    return;
                }
                root = *of;
            }
            if cx.local(root).is_some() && !matches!(cx.ty(*receiver).kind(), Kind::Ref(..)) {
                out.push(Known {
                    place: *receiver,
                    check: cond,
                    is_there,
                    is_all,
                });
            }
        }
        _ => {}
    }
}

fn root(cx: &BodyCx<'_>, mut e: ExprId) -> Option<LocalId> {
    while let ExprKind::Field(of, ..) = cx.kind(e) {
        e = *of;
    }
    cx.local(e)
}

/// `if x.is_some() { x.unwrap() }`
pub fn unwraps(cx: &BodyCx<'_>, e: ExprId, cond: ExprId, then: ExprId, els: Option<ExprId>) {
    if !cx.wants(UNNECESSARY_UNWRAP) && !cx.wants(PANICKING_UNWRAP) || cx.span(e).from_expansion() {
        return;
    }
    for (branch, is_true) in [(Some(then), true), (els, false)] {
        let Some(branch) = branch else { continue };
        let mut found = Vec::new();
        known(cx, cond, is_true, true, &mut found);
        for of in found {
            let Some(local) = root(cx, of.place) else {
                continue;
            };
            if cx.uses_mutably(cond, local) || cx.uses_mutably(branch, local) {
                continue;
            }
            any(cx.body, branch, &mut |u| {
                if let Some(mut m) = cx.method(u)
                    && cx.std_call(u).is_some_and(|name| {
                        name.starts_with("Option::") || name.starts_with("Result::")
                    })
                    && !cx.span(u).from_expansion()
                    && {
                        if let Some(inner) = cx.method(m.receiver).filter(|_| {
                            matches!(
                                cx.std_call(m.receiver),
                                Some("Option::as_ref" | "Result::as_ref")
                            )
                        }) {
                            m.receiver = inner.receiver;
                        }
                        true
                    }
                    && root(cx, m.receiver) == Some(local)
                    && cx.same(m.receiver, of.place)
                {
                    unwrapped(cx, e, u, m, &of, cond);
                }
                false
            });
        }
    }
}

fn unwrapped(cx: &BodyCx<'_>, outer: ExprId, u: ExprId, m: Method<'_>, of: &Known, cond: ExprId) {
    let takes = match m.name {
        "unwrap" | "expect" | "unwrap_unchecked" => true,
        "unwrap_err" | "expect_err" | "unwrap_err_unchecked" => false,
        _ => return,
    };
    let name = m.name;
    if takes != of.is_there {
        if name.ends_with("unchecked") {
            return;
        }
        let finding = Finding::new(
            PANICKING_UNWRAP,
            cx.span(u),
            format!("this call to `{name}()` will always panic"),
        );
        cx.lint(u, finding.also(cx.span(of.check), "because of this check"));
        return;
    }
    if name.ends_with("unchecked") {
        return;
    }
    let is_result = cx.is(cx.ty(of.place), "Result");
    let place = cx.text(of.place);
    let check = cx.method(of.check).map_or("", |check| check.name);
    let message = format!("called `{name}` on `{place}` after checking its variant with `{check}`");
    let finding = Finding::new(UNNECESSARY_UNWRAP, cx.span(u), message);
    let pattern = match (is_result, takes) {
        (false, _) => "Some(<item>)",
        (true, true) => "Ok(<item>)",
        (true, false) => "Err(<item>)",
    };
    let finding = match of.is_all && cx.span(cond).lo > cx.span(outer).lo {
        true => {
            let borrow = match cx.ty_adjusted(m.receiver).kind() {
                Kind::Ref(_, Mutability::Mut) => "&mut ",
                Kind::Ref(..) => "&",
                _ => "",
            };
            let text = format!("let {pattern} = {borrow}{place}");
            finding.suggest("try", cx.span(cond), text, Applicability::Placeholders)
        }
        false => finding.help("try using `if let` or `match`"),
    };
    cx.lint(u, finding);
}
