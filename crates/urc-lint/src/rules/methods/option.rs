//! Calls on `Option` and `Result`.

use crate::cx::{BodyCx, Method, Prec};
use crate::diag::{Applicability, Finding};
use crate::lint::*;
use crate::tree::SpanExt;
use urc_hir::*;

pub fn check(cx: &BodyCx<'_>, e: ExprId, name: &str, m: Method<'_>) {
    let Some((of, method)) = name.split_once("::") else {
        return;
    };
    if !matches!(of, "Option" | "Result") {
        return;
    }
    match method {
        "unwrap" | "expect" | "unwrap_err" | "expect_err" => {
            unwrap(cx, e, of, m);
            literal_unwrap(cx, e, m);
        }
        "unwrap_or" => {
            unwrap_or(cx, e, of, m);
            literal_unwrap(cx, e, m);
        }
        "unwrap_or_else" => {
            unwrap_or_else(cx, e, of, m);
            lazy(cx, e, m, m.args[0]);
        }
        "map_or" => map_or(cx, e, of, m),
        "map_or_else" => map_or_else(cx, e, of, m),
        "and_then" => {
            bind(
                cx,
                e,
                m,
                if of == "Option" { "Some" } else { "Ok" },
                "and_then",
            );
            lazy(cx, e, m, m.args[0]);
        }
        "or_else" => {
            if of == "Result" {
                bind(cx, e, m, "Err", "or_else");
            }
            lazy(cx, e, m, m.args[0]);
        }
        "ok_or_else" | "get_or_insert_with" => lazy(cx, e, m, m.args[0]),
        "map" => map(cx, e, of, m),
        "map_err" => map_err(cx, e, m),
        "is_some" | "is_none" => is_some(cx, e, of, method, m),
        "as_deref" | "as_deref_mut" => needless_as_deref(cx, e, m),
        "take" => needless_take(cx, e, m),
        "filter" => {
            if let Some(("Some", value)) = cx.wrapped(m.receiver)
                && let Some((pat, body)) = cx.closure1(m.args[0])
                && matches!(cx.pat(pat), PatKind::Wild)
                && cx.lit(cx.peel_blocks(body)).is_none()
                && cx.msrv(1, 62)
            {
                let body = cx.text_at(cx.peel_blocks(body), Prec::Postfix, cx.span(e));
                let text = format!("{body}.then_some({})", cx.text_in(value, cx.span(e)));
                let message = "use of `Some(x).filter(|_| predicate)`";
                let help = "consider using `bool::then_some` instead";
                cx.replace_maybe(SOME_FILTER, e, message, help, text);
            }
        }
        _ => {}
    }
}

fn unwrap(cx: &BodyCx<'_>, e: ExprId, of: &str, m: Method<'_>) {
    // `x.ok().expect(…)`, `x.err().unwrap()`
    if m.name == "expect"
        && let Some(ok) = cx.std_method(m.receiver, "Result::ok")
        && error_type(cx, ok.receiver).is_some_and(|ty| cx.implements(ty, "Debug"))
    {
        let finding = Finding::new(
            OK_EXPECT,
            cx.span(e),
            "called `ok().expect()` on a `Result` value",
        );
        let span = cx.call_span(m.receiver, &ok);
        cx.lint(
            e,
            finding.suggest_all(
                "call `expect()` directly on the `Result`",
                vec![(
                    span.with_lo(cx.span(ok.receiver).hi)
                        .with_hi(cx.span(m.receiver).hi),
                    String::new(),
                )],
                Applicability::Exact,
            ),
        );
    }
    if m.name == "expect"
        && let Some(err) = cx.std_method(m.receiver, "Result::err")
        && cx.msrv(1, 17)
        && ok_type(cx, err.receiver).is_some_and(|ty| cx.implements(ty, "Debug"))
    {
        let span = err.name_span.to(m.name_span);
        let finding = Finding::new(
            ERR_EXPECT,
            span,
            "called `.err().expect()` on a `Result` value",
        );
        cx.lint(
            e,
            finding.suggest("try", span, "expect_err", Applicability::Exact),
        );
    }
    or_then_unwrap(cx, e, m);
    let get = cx
        .method(m.receiver)
        .filter(|get| matches!(get.name, "get" | "get_mut"));
    if m.name == "unwrap"
        && let Some(get) = get
        && let Some(name) = cx.std_call(m.receiver)
        && cx.wants(GET_UNWRAP)
        && !(cx.is_test() && cx.inputs.conf.allow_unwrap_in_tests)
    {
        let kind = match name.split("::").next() {
            Some("slice" | "array") => match *cx.peel_refs(cx.ty(get.receiver)).kind() {
                urc_ty::TyKind::Adt(..) => "Vec",
                _ => "slice",
            },
            Some("VecDeque") => "VecDeque",
            Some("HashMap") if get.name == "get" => "HashMap",
            Some("BTreeMap") if get.name == "get" => "BTreeMap",
            _ => "",
        };
        if !kind.is_empty() {
            let is_index = !kind.contains("lice") && kind != "Vec" && kind != "VecDeque"
                || cx.ty(get.args[0]) == urc_ty::Ty::USIZE
                || cx.range(get.args[0]).is_some();
            if is_index {
                cx.lint(
                    e,
                    Finding::new(
                        GET_UNWRAP,
                        cx.span(e),
                        format!("called `.{}().unwrap()` on a {kind}", get.name),
                    )
                    .help("using `[]` is clearer and more concise"),
                );
            }
        }
    }
    let (lint, allowed) = match m.name {
        "unwrap" | "unwrap_err" => (UNWRAP_USED, cx.inputs.conf.allow_unwrap_in_tests),
        _ => (EXPECT_USED, cx.inputs.conf.allow_expect_in_tests),
    };
    if !cx.wants(lint) || allowed && cx.is_test() {
        return;
    }
    let in_const = cx.in_const(e);
    let conf = &cx.inputs.conf;
    if in_const
        && (if m.name.starts_with("unwrap") {
            conf.allow_unwrap_in_consts
        } else {
            conf.allow_expect_in_consts
        })
    {
        return;
    }
    // `Result<T, !>` can't fail.
    let never = match m.name {
        "unwrap" | "expect" if of == "Result" => error_type(cx, m.receiver),
        "unwrap_err" | "expect_err" => ok_type(cx, m.receiver),
        _ => None,
    };
    if never.is_some_and(|ty| ty.is_never() || cx.is(ty, "Infallible")) {
        return;
    }
    let article = if of == "Option" { "an" } else { "a" };
    cx.lint(
        e,
        Finding::new(
            lint,
            cx.span(e),
            format!("used `{}()` on {article} `{of}` value", m.name),
        ),
    );
}

pub fn result_types(cx: &BodyCx<'_>, e: ExprId) -> Option<(urc_ty::Ty, urc_ty::Ty)> {
    match *cx.peel_refs(cx.ty(e)).kind() {
        urc_ty::TyKind::Adt(_, args) if cx.is(cx.peel_refs(cx.ty(e)), "Result") => {
            Some((args.ty(0), args.ty(1)))
        }
        _ => None,
    }
}

fn ok_type(cx: &BodyCx<'_>, e: ExprId) -> Option<urc_ty::Ty> {
    Some(result_types(cx, e)?.0)
}

fn error_type(cx: &BodyCx<'_>, e: ExprId) -> Option<urc_ty::Ty> {
    Some(result_types(cx, e)?.1)
}

/// `x.or(Some(y)).unwrap()`
fn or_then_unwrap(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    if m.name != "unwrap" {
        return;
    }
    let (or, wanted) = if let Some(or) = cx.std_method(m.receiver, "Option::or") {
        (or, "Some")
    } else if let Some(or) = cx.std_method(m.receiver, "Result::or") {
        (or, "Ok")
    } else {
        return;
    };
    let Some((variant, value)) = cx.wrapped(or.args[0]) else {
        return;
    };
    if variant != wanted {
        return;
    }
    let what = if wanted == "Some" {
        "`.or(Some(…)).unwrap()`"
    } else {
        "`.or(Ok(…)).unwrap()`"
    };
    let span = or.name_span.to(cx.span(e).shrink_to_hi());
    let text = format!("unwrap_or({})", cx.text_in(value, span));
    let finding = Finding::new(OR_THEN_UNWRAP, span, format!("found {what}"));
    cx.lint(e, finding.suggest("try", span, text, Applicability::Exact));
}

/// `Some(1).unwrap()`
fn literal_unwrap(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    if !cx.wants(UNNECESSARY_LITERAL_UNWRAP) {
        return;
    }
    let made = if cx.is_none(m.receiver) {
        Some(("None", None))
    } else {
        cx.wrapped(m.receiver)
            .map(|(name, value)| (name, Some(value)))
    };
    let Some((variant, value)) = made else { return };
    if cx.span(m.receiver).from_expansion() {
        return;
    }
    let takes_err = m.name.ends_with("_err");
    let text = match (variant, value) {
        ("Some" | "Ok", Some(value)) if !takes_err => cx.text_in(value, cx.span(e)).to_owned(),
        ("Err", Some(value)) if takes_err => cx.text_in(value, cx.span(e)).to_owned(),
        ("None", _) if m.name == "unwrap" => "panic!()".to_owned(),
        ("None", _) if m.name == "expect" => {
            format!("panic!({})", cx.text_in(m.args[0], cx.span(e)))
        }
        ("None", _) if m.name == "unwrap_or" => cx.text_in(m.args[0], cx.span(e)).to_owned(),
        _ => return,
    };
    let call = format!("{}()", m.name);
    let finding = Finding::new(
        UNNECESSARY_LITERAL_UNWRAP,
        cx.span(e),
        format!("used `{call}` on `{variant}` value"),
    );
    let help = format!("remove the `{variant}` and `{call}`");
    cx.lint(
        e,
        finding.suggest(help, cx.span(e), text, Applicability::Exact),
    );
}

/// `x.unwrap_or(vec![])` and the like, and `x.map(f).unwrap_or(y)`.
fn unwrap_or(cx: &BodyCx<'_>, e: ExprId, of: &str, m: Method<'_>) {
    if of == "Option"
        && cx.std_method(m.receiver, "Option::map").is_some()
        && cx.wants(MAP_UNWRAP_OR)
        && !cx.span(m.args[0]).from_expansion()
        // `f` could own what `y` borrows.
        && (cx.is_copy(cx.ty(m.args[0])) || cx.is_pure(m.args[0]) && cx.lit(m.args[0]).is_some())
    {
        let instead = match cx.bool_lit(m.args[0]) {
            Some(false) if cx.msrv(1, 70) => "is_some_and(<f>)".to_owned(),
            _ if cx.is_none(m.args[0]) => "and_then(<f>)".to_owned(),
            _ => "map_or(<a>, <f>)".to_owned(),
        };
        let finding = Finding::new(
            MAP_UNWRAP_OR,
            cx.span(e),
            "called `map(<f>).unwrap_or(<a>)` on an `Option` value".to_owned(),
        );
        cx.lint(e, finding.help(format!("use `{instead}` instead")));
    }
    unwrap_or_default(cx, e, m, m.args[0]);
}

/// Whether an expression makes the same as `Default::default()`.
pub fn is_default(cx: &BodyCx<'_>, e: ExprId) -> bool {
    let e = cx.peel_blocks(e);
    if let Some(value) = cx.value(e) {
        return value.is_zero() || value == crate::consts::Value::Bool(false);
    }
    if let ExprKind::Lit(lit) = cx.kind(e) {
        return matches!(lit.kind, urc_syntax::token::LitKind::Str)
            && lit.symbol.as_str().is_empty();
    }
    match cx.kind(e) {
        ExprKind::Tuple(parts) => return parts.iter().all(|&part| is_default(cx, part)),
        ExprKind::AddrOf(_, Mutability::Not, inner) => {
            return matches!(cx.kind(*inner), ExprKind::Array(parts) if parts.is_empty());
        }
        ExprKind::Path(_) => return cx.is_none(e),
        _ => {}
    }
    cx.std_call(e).is_some_and(is_constructor)
}

/// `Result::unwrap_or_default` came later than that of `Option`.
fn has_default_method(cx: &BodyCx<'_>, m: Method<'_>) -> bool {
    cx.is(cx.peel_refs(cx.ty(m.receiver)), "Option") || cx.msrv(1, 16)
}

/// `map.entry(k).or_insert(Vec::new())`
pub fn or_insert(cx: &BodyCx<'_>, e: ExprId) {
    let Some(name) = cx.std_call(e) else { return };
    if !matches!(name, "Entry::or_insert" | "Entry::or_insert_with")
        || !cx.wants(UNWRAP_OR_DEFAULT)
        || cx.span(e).from_expansion()
    {
        return;
    }
    let Some(m) = cx.method(e) else { return };
    let arg = m.args[0];
    let is_made = |value: ExprId| {
        matches!(cx.kind(cx.peel_blocks(value)), ExprKind::Call(_, args) if args.is_empty())
            && !cx.span(value).from_expansion()
            && is_default(cx, value)
    };
    let is_default = match name {
        "Entry::or_insert" => is_made(arg),
        _ => match cx.closure0(arg) {
            Some(body) => is_made(body),
            None => cx
                .path_def(arg)
                .and_then(|def| cx.std_name(def))
                .is_some_and(is_constructor),
        },
    };
    if is_default && cx.msrv(1, 28) && cx.is_certain(m.receiver) {
        let span = cx.call_span(e, &m);
        let finding = Finding::new(
            UNWRAP_OR_DEFAULT,
            span,
            format!("use of `{}` to construct default value", m.name),
        );
        cx.lint(
            e,
            finding.suggest("try", span, "or_default()", Applicability::Exact),
        );
    }
}

fn is_constructor(name: &str) -> bool {
    matches!(
        name,
        "Default::default"
            | "Vec::new"
            | "String::new"
            | "HashMap::new"
            | "HashSet::new"
            | "BTreeMap::new"
            | "BTreeSet::new"
            | "VecDeque::new"
            | "LinkedList::new"
            | "BinaryHeap::new"
    )
}

fn unwrap_or_default(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>, value: ExprId) {
    if cx.wants(UNWRAP_OR_DEFAULT)
        && !cx.span(value).from_expansion()
        && matches!(cx.kind(cx.peel_blocks(value)), ExprKind::Call(_, args) if args.is_empty())
        && is_default(cx, value)
        && has_default_method(cx, m)
        && cx.is_certain(m.receiver)
    {
        let span = cx.call_span(e, &m);
        let finding = Finding::new(
            UNWRAP_OR_DEFAULT,
            span,
            format!("use of `{}` to construct default value", m.name),
        );
        cx.lint(
            e,
            finding.suggest("try", span, "unwrap_or_default()", Applicability::Exact),
        );
    }
}

fn unwrap_or_else(cx: &BodyCx<'_>, e: ExprId, of: &str, m: Method<'_>) {
    let f = m.args[0];
    if let Some(body) = cx.closure0(f) {
        unwrap_or_default(cx, e, m, body);
    } else if cx.wants(UNWRAP_OR_DEFAULT)
        && of == "Option"
        && cx.is_certain(m.receiver)
        && let Some(def) = cx.path_def(f)
        && let Some(name) = cx.std_name(def)
        && is_constructor(name)
    {
        let span = cx.call_span(e, &m);
        let finding = Finding::new(
            UNWRAP_OR_DEFAULT,
            span,
            "use of `unwrap_or_else` to construct default value",
        );
        cx.lint(
            e,
            finding.suggest("try", span, "unwrap_or_default()", Applicability::Exact),
        );
    }
    let map = match of {
        "Option" => cx.std_method(m.receiver, "Option::map"),
        _ => cx.std_method(m.receiver, "Result::map"),
    };
    if let Some(map) = map
        && cx.wants(MAP_UNWRAP_OR)
        && (of == "Option" || cx.msrv(1, 41))
        && !moves_same(cx, map.args[0], f)
    {
        let article = if of == "Option" { "an" } else { "a" };
        let finding = Finding::new(
            MAP_UNWRAP_OR,
            cx.span(e),
            format!("called `map(<f>).unwrap_or_else(<g>)` on {article} `{of}` value"),
        );
        let outer = cx.span(e);
        let text = format!(
            "{}.map_or_else({}, {})",
            cx.text_at(map.receiver, Prec::Postfix, outer),
            cx.text_in(f, outer),
            cx.text_in(map.args[0], outer)
        );
        cx.lint(e, finding.suggest("try", outer, text, Applicability::Exact));
    }
}

/// Whether a function says what type it's for, which the types around may need.
pub fn is_typed(cx: &BodyCx<'_>, f: ExprId) -> bool {
    match cx.kind(f) {
        ExprKind::Closure(id) => {
            let closure = &cx.body.closures[id.index()];
            closure.params.iter().any(|(_, ty)| ty.is_some()) || closure.ret.is_some()
        }
        ExprKind::Path(QPath::Resolved(_, path)) => path.segments.iter().any(|s| s.args.is_some()),
        _ => false,
    }
}

/// Whether two closures use a same local in a way that they can't both have.
fn moves_same(cx: &BodyCx<'_>, a: ExprId, b: ExprId) -> bool {
    let mut mutated = false;
    crate::tree::any(cx.body, a, &mut |e| {
        if let Some(local) = cx.local(e) {
            mutated |= cx.uses(b, local) && !cx.is_copy(cx.ty(e));
        }
        mutated
    })
}

fn map_or(cx: &BodyCx<'_>, e: ExprId, of: &str, m: Method<'_>) {
    let (default, f) = (m.args[0], m.args[1]);
    if of == "Option" && cx.is_none(default) {
        let is_some = cx.path_def(f).and_then(|def| cx.std_name(def)) == Some("Option::Some");
        let wraps = cx
            .closure1(f)
            .and_then(|(_, body)| cx.wrapped(cx.peel_blocks(body)))
            .is_some_and(|(name, _)| name == "Some");
        if is_some {
            return;
        }
        let instead = if wraps { "map" } else { "and_then" };
        let span = cx.span(e);
        let body = cx.closure1(f).filter(|_| wraps);
        let function =
            match body.and_then(|(pat, body)| Some((pat, cx.wrapped(cx.peel_blocks(body))?.1))) {
                Some((pat, value)) => {
                    format!(
                        "|{}| {}",
                        cx.snippet(cx.pat_span(pat)),
                        cx.text_in(value, span)
                    )
                }
                None => cx.text_in(f, span).to_owned(),
            };
        let text = format!(
            "{}.{instead}({function})",
            cx.text_at(m.receiver, Prec::Postfix, span)
        );
        cx.replace(
            OPTION_MAP_OR_NONE,
            e,
            "called `map_or(None, ..)` on an `Option` value",
            &format!("try using `{instead}` instead"),
            text,
        );
        return;
    }
    if of == "Result"
        && cx.is_none(default)
        && cx.path_def(f).and_then(|def| cx.std_name(def)) == Some("Option::Some")
    {
        let text = format!("{}.ok()", cx.text_at(m.receiver, Prec::Postfix, cx.span(e)));
        cx.replace(
            RESULT_MAP_OR_INTO_OPTION,
            e,
            "called `map_or(None, Some)` on a `Result` value",
            "consider using `ok`",
            text,
        );
        return;
    }
    unnecessary_map_or(cx, e, of, m);
}

/// `x.map_or(false, |y| …)`
fn unnecessary_map_or(cx: &BodyCx<'_>, e: ExprId, of: &str, m: Method<'_>) {
    let Some(default) = cx.bool_lit(m.args[0]) else {
        return;
    };
    let f = m.args[1];
    if !cx.wants(UNNECESSARY_MAP_OR) || cx.span(m.receiver).ctxt != cx.span(e).ctxt {
        return;
    }
    let span = cx.span(e);
    // `|x| x == 5` can be `== Some(5)`.
    if let Some((pat, body)) = cx.closure1(f)
        && let Some(local) = cx.pat_local(pat)
        && let ExprKind::Binary(op, a, b) = cx.kind(cx.peel_blocks(body))
        && (*op == BinOpKind::Eq && !default || *op == BinOpKind::Ne && default)
        && (cx.local(*a) == Some(local)) != (cx.local(*b) == Some(local))
        && !cx.span(cx.peel_blocks(body)).from_expansion()
    {
        let value = if cx.local(*a) == Some(local) { *b } else { *a };
        if !cx.uses(value, local)
            && !cx.span(m.receiver).from_expansion()
            && cx.is_copy(cx.ty(*a))
            && is_cheap(cx, value)
            && cx.ty(*a) == cx.ty(*b)
            && !matches!(cx.ty_adjusted(m.receiver).kind(), urc_ty::TyKind::Ref(..))
            && cx.implements(cx.ty(m.receiver), "PartialEq")
        {
            let wrap = if of == "Option" { "Some" } else { "Ok" };
            let op = op.as_str();
            let text = format!(
                "{} {op} {wrap}({})",
                cx.text_at(m.receiver, Prec::BitOr, span),
                cx.text_in(value, span)
            );
            let is_inside = cx.parent(e).is_some_and(|parent| match cx.kind(parent) {
                ExprKind::Binary(op, ..) => Prec::of(*op) >= Prec::Compare,
                ExprKind::Unary(..) | ExprKind::Cast(..) | ExprKind::MethodCall { .. } => true,
                _ => false,
            });
            let text = if is_inside { format!("({text})") } else { text };
            let help = "use a standard comparison instead";
            cx.replace(
                UNNECESSARY_MAP_OR,
                e,
                "this `map_or` can be simplified",
                help,
                text,
            );
            return;
        }
    }
    let instead = match (default, of) {
        (false, "Option") if cx.msrv(1, 70) => "is_some_and",
        (false, _) if cx.msrv(1, 70) => "is_ok_and",
        (true, "Option") if cx.msrv(1, 82) => "is_none_or",
        _ => return,
    };
    let finding = Finding::new(UNNECESSARY_MAP_OR, span, "this `map_or` can be simplified");
    let edits = vec![
        (m.name_span, instead.to_owned()),
        (
            cx.span(m.args[0]).to(cx.span(f).shrink_to_lo()),
            String::new(),
        ),
    ];
    let help = format!("use {instead} instead");
    cx.lint(e, finding.suggest_all(help, edits, Applicability::Exact));
}

fn map_or_else(cx: &BodyCx<'_>, e: ExprId, of: &str, m: Method<'_>) {
    if of != "Result" {
        return;
    }
    let is_none = cx
        .closure1(m.args[0])
        .is_some_and(|(_, body)| cx.is_none(cx.peel_blocks(body)));
    let is_some = cx.path_def(m.args[1]).and_then(|def| cx.std_name(def)) == Some("Option::Some");
    if is_none && is_some {
        let text = format!("{}.ok()", cx.text_at(m.receiver, Prec::Postfix, cx.span(e)));
        let message = "called `map_or_else(|_| None, Some)` on a `Result` value";
        cx.replace(
            RESULT_MAP_OR_INTO_OPTION,
            e,
            message,
            "consider using `ok`",
            text,
        );
    }
    if cx.is_identity(m.args[1]) {
        let text = format!(
            "{}.unwrap_or_else({})",
            cx.text_at(m.receiver, Prec::Postfix, cx.span(e)),
            cx.text_in(m.args[0], cx.span(e))
        );
        let message = "unused \"map closure\" when calling `Result::map_or_else` value";
        cx.replace(
            UNNECESSARY_RESULT_MAP_OR_ELSE,
            e,
            message,
            "consider using `unwrap_or_else`",
            text,
        );
    }
}

/// `x.and_then(|y| Some(f(y)))`
fn bind(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>, wrap: &str, name: &str) {
    if !cx.wants(BIND_INSTEAD_OF_MAP) {
        return;
    }
    let f = m.args[0];
    let (instead, of) = match wrap {
        "Some" => ("map", "Option"),
        "Ok" => ("map", "Result"),
        _ => ("map_err", "Result"),
    };
    if cx.path_def(f).and_then(|def| cx.std_name(def)) == Some(&*format!("{of}::{wrap}")) {
        let text = cx.text_at(m.receiver, Prec::Postfix, cx.span(e));
        let message = format!("using `{of}.{name}({wrap})`, which is a no-op");
        let help = "use the expression directly";
        cx.replace(BIND_INSTEAD_OF_MAP, e, &message, help, text);
        return;
    }
    let Some((_, body)) = cx.closure1(f) else {
        return;
    };
    let mut values = Vec::new();
    if !results(cx, body, wrap, &mut values) || cx.can_leave(body) {
        return;
    }
    let mut edits = vec![(m.name_span, instead.to_owned())];
    for (whole, value) in values {
        let whole = cx.span(whole);
        let value = cx.span(value);
        if whole.ctxt != cx.span(e).ctxt || value.ctxt != whole.ctxt {
            return;
        }
        edits.push((whole, cx.snippet(value).to_owned()));
    }
    let message = format!(
        "using `{of}.{name}(|x| {wrap}(y))`, which is more succinctly expressed as `{instead}(|x| y)`"
    );
    let finding = Finding::new(BIND_INSTEAD_OF_MAP, cx.span(e), message);
    cx.lint(
        e,
        finding.suggest_all(
            format!("use `{instead}` instead"),
            edits,
            Applicability::Exact,
        ),
    );
}

/// Collects the values that `e` can have, if they are all `wrap(…)`.
fn results(cx: &BodyCx<'_>, e: ExprId, wrap: &str, out: &mut Vec<(ExprId, ExprId)>) -> bool {
    match cx.kind(e) {
        ExprKind::Block(block, None) => block.tail.is_some_and(|tail| results(cx, tail, wrap, out)),
        ExprKind::If {
            then,
            els: Some(els),
            ..
        } => results(cx, *then, wrap, out) && results(cx, *els, wrap, out),
        ExprKind::Match {
            arms,
            source: MatchSource::Normal,
            ..
        } => !arms.is_empty() && arms.iter().all(|arm| results(cx, arm.body, wrap, out)),
        _ => match cx.wrapped(e) {
            Some((name, value)) if name == wrap && !cx.span(e).from_expansion() => {
                out.push((e, value));
                true
            }
            _ => false,
        },
    }
}

fn is_place(cx: &BodyCx<'_>, e: ExprId) -> bool {
    match cx.kind(e) {
        ExprKind::Path(_) => matches!(
            cx.path_res(e),
            Some(Res::Local(_) | Res::Def(DefKind::Static { .. }, _))
        ),
        ExprKind::Field(..) | ExprKind::Index(..) | ExprKind::Unary(UnOp::Deref, _) => true,
        _ => false,
    }
}

/// Whether a value is as cheap to make as a closure that makes it, and can't fail.
fn is_cheap(cx: &BodyCx<'_>, e: ExprId) -> bool {
    let is_int = |e: ExprId| cx.ty(e).is_integral();
    match cx.kind(e) {
        ExprKind::Lit(_) => true,
        ExprKind::Path(_) => match cx.path_res(e) {
            Some(Res::Local(_)) => true,
            Some(Res::Def(DefKind::Ctor(..) | DefKind::Fn, _)) => true,
            Some(Res::Def(DefKind::Const | DefKind::AssocConst, _)) => true,
            Some(Res::Def(DefKind::Static { .. }, _)) => true,
            Some(Res::ConstParam { .. } | Res::SelfCtor(_)) => true,
            _ => matches!(
                cx.kind(e),
                ExprKind::Path(QPath::TypeRelative(..) | QPath::LangItem(..))
            ),
        },
        ExprKind::Field(inner, _) => is_cheap(cx, *inner) && !cx.is_adjusted(*inner),
        ExprKind::Tuple(es) | ExprKind::Array(es) => es.iter().all(|&e| is_cheap(cx, e)),
        ExprKind::Struct { fields, tail, .. } => {
            fields.iter().all(|field| is_cheap(cx, field.expr)) && matches!(tail, StructTail::None)
        }
        // Of a value, the closure can make it static.
        ExprKind::AddrOf(_, _, inner) => is_cheap(cx, *inner) && is_place(cx, *inner),
        ExprKind::Cast(inner, _) => is_cheap(cx, *inner),
        ExprKind::Unary(UnOp::Not, inner) => {
            is_cheap(cx, *inner) && !cx.types.overloaded.contains_key(&e)
        }
        ExprKind::Unary(UnOp::Neg, inner) => {
            // Of an integer that isn't a literal, it can overflow.
            is_cheap(cx, *inner) && (cx.lit(*inner).is_some() || cx.ty(e).is_float())
        }
        ExprKind::Unary(UnOp::Deref, inner) => {
            is_cheap(cx, *inner)
                && !cx.types.overloaded.contains_key(&e)
                && matches!(cx.ty(*inner).kind(), urc_ty::TyKind::Ref(..))
        }
        ExprKind::Binary(op, a, b) => {
            use BinOpKind::*;
            let fails = match op {
                Add | Sub | Mul | Shl | Shr => {
                    is_int(e) && !(cx.lit(*a).is_some() && cx.lit(*b).is_some())
                }
                Div | Rem => is_int(e) && !cx.int_lit(*b).is_some_and(|b| b != 0),
                _ => false,
            };
            !fails && !cx.types.overloaded.contains_key(&e) && is_cheap(cx, *a) && is_cheap(cx, *b)
        }
        ExprKind::Block(block, None) => {
            block.stmts.is_empty()
                && !block.unsafe_
                && block.tail.is_some_and(|tail| is_cheap(cx, tail))
        }
        ExprKind::Call(f, args) => {
            let is_ctor = matches!(
                cx.path_res(*f),
                Some(Res::Def(DefKind::Ctor(..), _) | Res::SelfCtor(_))
            );
            is_ctor && args.iter().all(|&arg| is_cheap(cx, arg))
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            args.is_empty()
                && matches!(
                    cx.std_call(e),
                    Some(
                        "slice::len"
                            | "str::len"
                            | "Vec::len"
                            | "String::len"
                            | "slice::is_empty"
                            | "str::is_empty"
                            | "Vec::is_empty"
                            | "String::is_empty"
                    )
                )
                && is_cheap(cx, *receiver)
        }
        _ => false,
    }
}

/// `x.unwrap_or_else(|| 5)`
fn lazy(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>, f: ExprId) {
    if !cx.wants(UNNECESSARY_LAZY_EVALUATIONS) {
        return;
    }
    let ExprKind::Closure(id) = cx.kind(f) else {
        return;
    };
    let closure = &cx.body.closures[id.index()];
    let uses_param = closure.params.iter().any(|(pat, _)| {
        !matches!(cx.pat(*pat), PatKind::Wild)
            && !cx.pat_local(*pat).is_some_and(|local| {
                cx.body.local(local).name.as_str().starts_with('_') && !cx.uses(closure.body, local)
            })
    });
    if closure.kind != ClosureKind::Closure || uses_param {
        return;
    }
    let body = closure.body;
    if matches!(cx.wrapped(body), Some(("Err", _))) && m.name == "or_else" {
        return;
    }
    if cx.span(body).from_expansion() || !is_cheap(cx, body) || cx.has_comment(cx.span(f)) {
        return;
    }
    // Moving a local out would change what can be done with it later.
    let moves = crate::tree::any(cx.body, body, &mut |e| {
        cx.local(e).is_some() && cx.needs_drop(cx.ty(e))
    });
    if moves {
        return;
    }
    let instead = match m.name {
        "unwrap_or_else" => "unwrap_or",
        "and_then" => "and",
        "or_else" => "or",
        "ok_or_else" => "ok_or",
        "get_or_insert_with" => "get_or_insert",
        _ => return,
    };
    let of = match cx.std_ty(cx.peel_refs(cx.ty(m.receiver))) {
        Some("Option") => "`Option::None`",
        Some("Result") => "`Result::Err`",
        _ => return,
    };
    let what = match m.name {
        "and_then" => return,
        _ => format!("unnecessary closure used to substitute value for {of}"),
    };
    let span = cx.call_span(e, &m);
    let finding = Finding::new(UNNECESSARY_LAZY_EVALUATIONS, cx.span(e), what);
    let text = format!("{instead}({})", cx.text_in(body, span));
    let help = format!("use `{instead}` instead");
    cx.lint(e, finding.suggest(help, span, text, Applicability::Exact));
}

fn map(cx: &BodyCx<'_>, e: ExprId, of: &str, m: Method<'_>) {
    let f = m.args[0];
    if cx.is_identity(f) && !is_typed(cx, f) {
        let message = "unnecessary map of the identity function";
        let span = cx.span(e).with_lo(cx.span(m.receiver).hi);
        let finding = Finding::new(MAP_IDENTITY, span, message);
        cx.lint(
            e,
            finding.suggest("remove the call to `map`", span, "", Applicability::Exact),
        );
        return;
    }
    option_as_ref_deref(cx, e, of, m);
    super::clones::map_clone(cx, e, m);
    // `x.map(f);` where `f` gives `()`.
    let lint = if of == "Option" {
        OPTION_MAP_UNIT_FN
    } else {
        RESULT_MAP_UNIT_FN
    };
    let crate::tree::Role::Stmt { semi: true } = cx.role(e) else {
        return;
    };
    let output = match *cx.ty(e).kind() {
        urc_ty::TyKind::Adt(_, args) => args.ty(0),
        _ => return,
    };
    if !cx.wants(lint) || !output.is_unit() && !output.is_never() {
        return;
    }
    let function = match cx.kind(f) {
        ExprKind::Closure(_) => {
            // More than one statement would read worse in an `if let`.
            let Some((_, body)) = cx.closure1(f) else {
                return;
            };
            if matches!(cx.kind(body), ExprKind::Block(block, _) if block.stmts.is_empty() && block.tail.is_none())
            {
                return;
            }
            "closure"
        }
        _ => "function",
    };
    let article = if of == "Option" { "an" } else { "a" };
    let finding = Finding::new(
        lint,
        cx.span(e),
        format!(
            "called `map(f)` on {article} `{of}` value where `f` is a {function} that returns the unit type `()`"
        ),
    );
    cx.lint(e, finding.help("use `if let` instead"));
}

/// `x.as_ref().map(String::as_str)`
fn option_as_ref_deref(cx: &BodyCx<'_>, e: ExprId, of: &str, m: Method<'_>) {
    // The closure can take a reference to a reference.
    let is_ref = match *cx.ty(m.receiver).kind() {
        urc_ty::TyKind::Adt(_, args) if of == "Option" => match *args.ty(0).kind() {
            urc_ty::TyKind::Ref(inner, _) => matches!(inner.kind(), urc_ty::TyKind::Ref(..)),
            _ => false,
        },
        _ => return,
    };
    if is_ref {
        return;
    }
    if of != "Option" || !cx.wants(OPTION_AS_REF_DEREF) || !cx.msrv(1, 40) {
        return;
    }
    let (as_ref, is_mut) = if let Some(as_ref) = cx.std_method(m.receiver, "Option::as_ref") {
        (as_ref, false)
    } else if let Some(as_mut) = cx.std_method(m.receiver, "Option::as_mut") {
        (as_mut, true)
    } else {
        return;
    };
    let f = m.args[0];
    let is_deref = |name: &str| {
        matches!(
            name,
            "Deref::deref"
                | "DerefMut::deref_mut"
                | "CString::as_c_str"
                | "OsString::as_os_str"
                | "PathBuf::as_path"
                | "String::as_str"
                | "String::as_mut_str"
                | "Vec::as_slice"
                | "Vec::as_mut_slice"
        )
    };
    let derefs = match cx.closure1(f) {
        Some((pat, body)) => {
            let body = cx.peel_blocks(body);
            let local = cx.pat_local(pat);
            match cx.kind(body) {
                ExprKind::MethodCall { receiver, .. } => {
                    cx.std_call(body).is_some_and(is_deref)
                        && local.is_some()
                        && cx.local(*receiver) == local
                }
                ExprKind::AddrOf(BorrowKind::Ref, m, inner) => {
                    let twice = |e: ExprId| match cx.kind(e) {
                        ExprKind::Unary(UnOp::Deref, e) => match cx.kind(*e) {
                            ExprKind::Unary(UnOp::Deref, e) => Some(*e),
                            _ => None,
                        },
                        _ => None,
                    };
                    (*m == Mutability::Mut) == is_mut
                        && local.is_some()
                        && twice(*inner).and_then(|e| cx.local(e)) == local
                }
                _ => false,
            }
        }
        None => (cx.path_def(f).and_then(|def| cx.std_name(def))).is_some_and(is_deref),
    };
    if !derefs {
        return;
    }
    let instead = if is_mut { "as_deref_mut" } else { "as_deref" };
    let text = format!(
        "{}.{instead}()",
        cx.text_at(as_ref.receiver, Prec::Postfix, cx.span(e))
    );
    let called = if is_mut { "as_mut" } else { "as_ref" };
    cx.replace(
        OPTION_AS_REF_DEREF,
        e,
        &format!(
            "called `.{called}().map({})` on an `Option` value",
            cx.text_in(f, cx.span(e))
        ),
        &format!("consider using {instead}"),
        text,
    );
}

fn map_err(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    let f = m.args[0];
    if let Some((pat, body)) = cx.closure1(f)
        && matches!(cx.pat(pat), PatKind::Wild)
        && cx.wants(MAP_ERR_IGNORE)
        && !matches!(cx.kind(body), ExprKind::Block(..))
    {
        let head = cx.span(f).with_hi(cx.pat_span(pat).hi + 1);
        cx.lint(
            e,
            Finding::new(
                MAP_ERR_IGNORE,
                head,
                "`map_err(|_|...` wildcard pattern discards the original error",
            )
            .help("consider storing the original error as a source in the new error, or silence this warning using an ignored identifier (`.map_err(|_foo| ...`)"),
        );
    }
    if cx.is_identity(f) && !is_typed(cx, f) {
        let span = cx.span(e).with_lo(cx.span(m.receiver).hi);
        let finding = Finding::new(
            MAP_IDENTITY,
            span,
            "unnecessary map of the identity function",
        );
        cx.lint(
            e,
            finding.suggest(
                "remove the call to `map_err`",
                span,
                "",
                Applicability::Exact,
            ),
        );
    }
}

/// `x.find(…).is_some()`
fn is_some(cx: &BodyCx<'_>, e: ExprId, of: &str, name: &str, m: Method<'_>) {
    if of != "Option" || !cx.wants(SEARCH_IS_SOME) {
        return;
    }
    let Some(search) = cx.method(m.receiver) else {
        return;
    };
    let is_some = name == "is_some";
    let span = cx.span(e);
    match cx.std_call(m.receiver) {
        Some(called @ ("Iterator::find" | "Iterator::position" | "Iterator::rposition")) => {
            let f = search.args[0];
            let called = &called["Iterator::".len()..];
            let finding = Finding::new(
                SEARCH_IS_SOME,
                if is_some {
                    cx.call_span(e, &search)
                } else {
                    span
                },
                format!("called `{name}()` after searching an `Iterator` with `{called}`"),
            );
            // `find` passes references.
            let text = match cx.closure1(f) {
                Some((pat, _)) if called == "find" => match cx.pat(pat) {
                    PatKind::Ref(inner, _) => {
                        let inner = cx.snippet(cx.pat_span(*inner));
                        let rest = cx.snippet(cx.span(f).with_lo(cx.pat_span(pat).hi));
                        Some(format!("|{inner}{rest}"))
                    }
                    PatKind::Wild => Some(cx.text_in(f, span).to_owned()),
                    _ => None,
                },
                _ if called == "find" => None,
                _ => Some(cx.text_in(f, span).to_owned()),
            };
            let finding = match text {
                Some(f) if is_some => {
                    let span = cx.call_span(e, &search);
                    finding.suggest(
                        "consider using",
                        span,
                        format!("any({f})"),
                        Applicability::Exact,
                    )
                }
                Some(f) => {
                    let receiver = cx.text_at(search.receiver, Prec::Postfix, span);
                    let text = format!("!{receiver}.any({f})");
                    finding.suggest("consider using", span, text, Applicability::Exact)
                }
                None => finding.help("this is more succinctly expressed by calling `any()`"),
            };
            cx.lint(e, finding);
        }
        Some("str::find") => {
            let receiver = cx.text_at(search.receiver, Prec::Postfix, span);
            let arg = cx.text_in(search.args[0], span);
            let is_text = cx.peel_refs(cx.ty(search.args[0])) == urc_ty::Ty::STR
                || cx.is(cx.peel_refs(cx.ty(search.args[0])), "String");
            if !is_text {
                return;
            }
            let finding = Finding::new(
                SEARCH_IS_SOME,
                if is_some {
                    cx.call_span(e, &search)
                } else {
                    span
                },
                format!("called `{name}()` after calling `find()` on a string"),
            );
            let finding = match is_some {
                true => {
                    let span = cx.call_span(e, &search);
                    finding.suggest(
                        "consider using",
                        span,
                        format!("contains({arg})"),
                        Applicability::Exact,
                    )
                }
                false => {
                    let text = format!("!{receiver}.contains({arg})");
                    finding.suggest("consider using", span, text, Applicability::Exact)
                }
            };
            cx.lint(e, finding);
        }
        _ => {}
    }
}

fn needless_as_deref(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    if cx.ty(e) != cx.ty(m.receiver) || cx.is_adjusted(m.receiver) && m.name == "as_deref_mut" {
        return;
    }
    if m.name == "as_deref_mut" {
        // It reborrows: only of what isn't used again it's needless.
        let Some(local) = cx.local(m.receiver) else {
            return;
        };
        if cx.count_uses(cx.body.value, local) != 1
            || cx
                .around(e)
                .any(|e| matches!(cx.kind(e), ExprKind::Loop { .. } | ExprKind::Closure(_)))
        {
            return;
        }
    }
    cx.replace(
        NEEDLESS_OPTION_AS_DEREF,
        e,
        "derefed type is same as origin",
        "try",
        cx.text_at(m.receiver, Prec::Postfix, cx.span(e)),
    );
}

fn needless_take(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    // Of a temporary that nothing else can see.
    // A field or a dereferenced value is a place, any other value here isn't.
    let is_new = matches!(
        cx.kind(m.receiver),
        ExprKind::Call(..) | ExprKind::MethodCall { .. }
    );
    // What a guard leads to stays.
    if !is_new || !cx.is(cx.ty(m.receiver), "Option") {
        return;
    }
    let Some(def) = cx.callee(m.receiver) else {
        return;
    };
    let name = cx.hir.name(def).as_str();
    let span = cx.span(e).with_lo(cx.span(m.receiver).hi);
    let finding = Finding::new(
        NEEDLESS_OPTION_TAKE,
        cx.span(e),
        "called `Option::take()` on a temporary value",
    );
    cx.lint(
        e,
        finding.suggest(
            format!("`{name}` creates a temporary value, so calling take() has no effect"),
            span,
            "",
            Applicability::Maybe,
        ),
    );
}
