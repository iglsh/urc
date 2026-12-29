//! Calls on iterators.

use crate::cx::{BodyCx, Method, Prec};
use crate::diag::{Applicability, Finding};
use crate::lint::*;
use crate::tree::{Role, SpanExt};
use urc_hir::*;
use urc_ty::{Ty as Type, TyKind as Kind};

pub fn check(cx: &BodyCx<'_>, e: ExprId, name: &str, m: Method<'_>) {
    if let Some(name) = name.strip_prefix("Iterator::") {
        iterator(cx, e, name, m);
        return;
    }
    match name {
        "IntoIterator::into_iter" => into_iter(cx, e, m),
        "Vec::extend" | "Extend::extend" => extend(cx, e, m),
        "Vec::drain" | "VecDeque::drain" => drain(cx, e, m),
        "slice::get" | "VecDeque::get" => get(cx, e, name, m),
        "Vec::resize" => {
            if cx.is_lit(m.args[0], 0) && cx.int_lit(m.args[1]).is_some_and(|n| n != 0) {
                let finding = Finding::new(
                    VEC_RESIZE_TO_ZERO,
                    cx.span(e),
                    "emptying a vector with `resize`",
                );
                let finding = finding.help("the arguments may be inverted...");
                let span = cx.call_span(e, &m);
                let help = "...or you can empty the vector with";
                cx.lint(
                    e,
                    finding.suggest(help, span, "clear()", Applicability::Maybe),
                );
            }
        }
        "slice::sort" => sort_primitive(cx, e, m),
        "slice::sort_by" | "slice::sort_unstable_by" => sort_by(cx, e, m),
        _ => {}
    }
}

fn is_double_ended(cx: &BodyCx<'_>, ty: Type) -> bool {
    cx.implements(ty, "DoubleEndedIterator")
}

/// Whether the iterator doesn't leave a method to the trait.
fn has_own(cx: &BodyCx<'_>, ty: Type, method: &str) -> bool {
    let (Kind::Adt(adt, _), Some(iterator)) = (*ty.kind(), cx.std_trait("Iterator")) else {
        return false;
    };
    cx.tcx.trait_impls(iterator).iter().any(|&imp| {
        let of = cx.tcx.impl_trait_ref(imp);
        of.is_some_and(|of| matches!(*of.self_ty().kind(), Kind::Adt(def, _) if def == adt))
            && matches!(&cx.tcx.hir.item(imp).kind, ItemKind::Impl(i)
                if i.items.iter().any(|&item| cx.tcx.hir.name(item).as_str() == method))
    })
}

fn iterator(cx: &BodyCx<'_>, e: ExprId, name: &str, m: Method<'_>) {
    let before = cx.method(m.receiver);
    let called = cx.std_call(m.receiver).unwrap_or_default();
    match (name, before) {
        ("next", Some(first)) => next(cx, e, called, first),
        ("nth", _) => nth(cx, e, called, before, m),
        ("last", _) => last(cx, e, m),
        ("count", Some(first)) => count(cx, e, called, first),
        ("map", _) => {
            if cx.is_identity(m.args[0]) && !super::option::is_typed(cx, m.args[0]) {
                let help = "remove the call to `map`";
                cx.drop_call(
                    MAP_IDENTITY,
                    e,
                    &m,
                    "unnecessary map of the identity function",
                    help,
                );
            } else {
                super::clones::map_clone(cx, e, m);
                suspicious_map(cx, e, m);
            }
        }
        ("filter_map", _) => filter_map(cx, e, m),
        ("flat_map", _) => {
            let f = m.args[0];
            if cx.is_identity(f) {
                let span = cx.call_span(e, &m);
                let finding = Finding::new(
                    FLAT_MAP_IDENTITY,
                    span,
                    "use of `flat_map` with an identity function",
                );
                cx.lint(
                    e,
                    finding.suggest("try", span, "flatten()", Applicability::Exact),
                );
            }
            let gives_option = match cx.closure1(f) {
                Some((_, body)) => cx.is(cx.ty(body), "Option"),
                None => false,
            };
            if gives_option {
                let finding = Finding::new(
                    FLAT_MAP_OPTION,
                    m.name_span,
                    "used `flat_map` where `filter_map` could be used instead",
                );
                cx.lint(
                    e,
                    finding.suggest("try", m.name_span, "filter_map", Applicability::Exact),
                );
            }
        }
        ("flatten", Some(first)) if called == "Iterator::map" => {
            let gives = cx.closure1(first.args[0]).map(|(_, body)| cx.ty(body));
            let instead = match gives {
                Some(ty) if cx.is(ty, "Option") => "filter_map",
                _ => "flat_map",
            };
            let text = format!("{instead}({})", cx.text_in(first.args[0], cx.span(e)));
            let message = "called `map(..).flatten()` on `Iterator`";
            let help = format!("try replacing `map` with `{instead}` and remove the `.flatten()`");
            cx.merge_calls(MAP_FLATTEN, e, &first, message, &help, text);
        }
        ("fold", _) => fold(cx, e, m),
        ("step_by", _) if cx.is_lit(m.args[0], 0) => {
            let message = "`Iterator::step_by(0)` will panic at runtime";
            cx.lint(e, Finding::new(ITERATOR_STEP_BY_ZERO, cx.span(e), message));
        }
        ("cloned", _) => cloned(cx, e, m),
        ("collect", _) => collect(cx, e, called, before),
        ("for_each", Some(first)) if called == "Iterator::inspect" => {
            let span = first.name_span.to(cx.span(e).shrink_to_hi());
            let message = "called `inspect(..).for_each(..)` on an `Iterator`";
            let finding = Finding::new(INSPECT_FOR_EACH, span, message);
            cx.lint(
                e,
                finding.help("move the code from `inspect(..)` to `for_each(..)` and remove the `inspect(..)`"),
            );
        }
        ("skip", _) if cx.is_lit(m.args[0], 0) => {
            let finding = Finding::new(ITER_SKIP_ZERO, cx.span(m.args[0]), "usage of `.skip(0)`");
            let help = "if you meant to skip the first element, use";
            let finding = finding
                .suggest(help, cx.span(m.args[0]), "1", Applicability::Maybe)
                .note("this call to `skip` does nothing and is useless; remove it");
            cx.lint(e, finding);
        }
        ("any" | "all", _) => {
            any_all(cx, e, name, called, before, m);
            manual_contains(cx, e, name, called, before, m);
        }
        ("zip", _) => zip(cx, e, m),
        _ => {}
    }
}

fn next(cx: &BodyCx<'_>, e: ExprId, called: &str, first: Method<'_>) {
    match called {
        "Iterator::filter" => {
            let text = format!("find({})", cx.text_in(first.args[0], cx.span(e)));
            // `find` takes `&mut self`: what `filter` got by value has to be mutable.
            let is_place = cx.local(first.receiver).is_some_and(|local| {
                !cx.body.local(local).mutable
                    && !matches!(cx.ty(first.receiver).kind(), Kind::Ref(..))
            });
            let message = "called `filter(..).next()` on an `Iterator`. This is more succinctly expressed by calling `.find(..)` instead";
            if is_place {
                cx.lint(e, Finding::new(FILTER_NEXT, cx.span(e), message));
            } else {
                let text = format!(
                    "{}.{text}",
                    cx.text_at(first.receiver, Prec::Postfix, cx.span(e))
                );
                cx.replace(FILTER_NEXT, e, message, "try", text);
            }
        }
        "Iterator::skip_while" => {
            let finding = Finding::new(
                SKIP_WHILE_NEXT,
                cx.span(e),
                "called `skip_while(<p>).next()` on an `Iterator`",
            );
            cx.lint(
                e,
                finding.help("this is more succinctly expressed by calling `.find(!<p>)` instead"),
            );
        }
        "Iterator::filter_map" if cx.msrv(1, 30) => {
            let text = format!(
                "{}.find_map({})",
                cx.text_at(first.receiver, Prec::Postfix, cx.span(e)),
                cx.text_in(first.args[0], cx.span(e))
            );
            let message = "called `filter_map(..).next()` on an `Iterator`. This is more succinctly expressed by calling `.find_map(..)` instead";
            cx.replace(FILTER_MAP_NEXT, e, message, "try", text);
        }
        "Iterator::skip" => {
            let n = cx.text_in(first.args[0], cx.span(e));
            let span = cx.span(e).with_lo(cx.span(first.receiver).hi);
            let finding = Finding::new(
                ITER_SKIP_NEXT,
                span,
                "called `skip(..).next()` on an iterator",
            );
            cx.lint(
                e,
                finding.suggest(
                    "use `nth` instead",
                    span,
                    format!(".nth({n})"),
                    Applicability::Exact,
                ),
            );
        }
        "Iterator::rev" if is_double_ended(cx, cx.ty(first.receiver)) => {
            let span = cx.call_span(e, &first);
            let finding = Finding::new(MANUAL_NEXT_BACK, span, "manual backwards iteration");
            cx.lint(
                e,
                finding.suggest("use", span, "next_back()", Applicability::Exact),
            );
        }
        "slice::iter" => next_of_slice(cx, e, first),
        _ => {}
    }
}

/// `x[2..].iter().next()`, `[1, 2].iter().next()`
fn next_of_slice(cx: &BodyCx<'_>, e: ExprId, first: Method<'_>) {
    if !cx.wants(ITER_NEXT_SLICE) {
        return;
    }
    let in_loop = cx.role(e) == Role::LetInit && cx.around(e).any(|e| cx.while_loop(e).is_some());
    let is_iterated = cx.parent(e).is_some_and(|parent| cx.is_made_up(parent));
    if in_loop || is_iterated {
        return;
    }
    let receiver = first.receiver;
    let span = cx.span(e);
    let (text, what) = match cx.kind(receiver) {
        ExprKind::Index(base, index, _) => {
            let Some(range) = cx.range(*index) else {
                return;
            };
            let is_sliceable = |ty: Type| {
                matches!(ty.kind(), Kind::Slice(_) | Kind::Array(..)) || cx.is(ty, "Vec")
            };
            if range.end.is_some() || !is_sliceable(cx.peel_refs(cx.ty(*base))) {
                return;
            }
            let start = match range.start {
                Some(start) => match cx.int_lit(start) {
                    Some(start) => start.to_string(),
                    None => return,
                },
                None => "0".to_owned(),
            };
            let base = cx.text_at(*base, Prec::Postfix, span);
            (format!("{base}.get({start})"), "slice")
        }
        _ => match cx.peel_refs(cx.ty(receiver)).kind() {
            Kind::Array(..) => (
                format!("{}.first()", cx.text_at(receiver, Prec::Postfix, span)),
                "array",
            ),
            _ if cx.is(cx.peel_refs(cx.ty(receiver)), "Vec") => (
                format!("{}.first()", cx.text_at(receiver, Prec::Postfix, span)),
                "array",
            ),
            _ => return,
        },
    };
    let message = format!("using `.iter().next()` on an {what}").replace("an slice", "a slice");
    cx.replace(ITER_NEXT_SLICE, e, &message, "try calling", text);
}

fn nth(cx: &BodyCx<'_>, e: ExprId, called: &str, before: Option<Method<'_>>, m: Method<'_>) {
    let span = cx.span(e);
    if let Some(first) = before {
        let what = match called {
            "slice::iter" | "slice::iter_mut" => {
                let ty = cx.peel_refs(cx.ty(first.receiver));
                match cx.is(ty, "Vec") {
                    true => "`Vec`",
                    false => "slice",
                }
            }
            "VecDeque::iter" | "VecDeque::iter_mut" => "`VecDeque`",
            "str::bytes" => {
                // `.nth(n).unwrap()` and `.nth(n)` give a byte, not a reference.
                let unwraps = cx
                    .parent(e)
                    .is_some_and(|p| cx.std_call(p) == Some("Option::unwrap"))
                    && cx.role(e) == Role::Receiver;
                let outer = if unwraps { cx.parent(e).unwrap() } else { e };
                let is_text = cx.is(cx.peel_refs(cx.ty(first.receiver)), "String");
                let message = format!(
                    "called `.bytes().nth()` on a `{}`",
                    if is_text { "String" } else { "str" }
                );
                let base = cx.text_at(first.receiver, Prec::Postfix, span);
                let n = cx.text_in(m.args[0], span);
                let (help, text) = match unwraps {
                    true => ("try", format!("{base}.as_bytes()[{n}]")),
                    false => ("try", format!("{base}.as_bytes().get({n}).copied()")),
                };
                cx.replace(BYTES_NTH, outer, &message, help, text);
                return;
            }
            _ => "",
        };
        if !what.is_empty() {
            let is_mut = first.name == "iter_mut";
            let get = if is_mut { "get_mut" } else { "get" };
            let finding = Finding::new(
                ITER_NTH,
                span,
                format!("called `.{}().nth()` on a {what}", first.name),
            );
            let edit = first.name_span.to(m.name_span);
            let help = format!("`{get}` is equivalent but more concise");
            cx.lint(e, finding.suggest(help, edit, get, Applicability::Exact));
            return;
        }
    }
    let is_next = cx.hir.name(cx.def).as_str() == "next";
    if cx.is_lit(m.args[0], 0) && !is_next {
        let edit = cx.call_span(e, &m);
        let finding = Finding::new(
            ITER_NTH_ZERO,
            span,
            "called `.nth(0)` on a `std::iter::Iterator`, when `.next()` is equivalent",
        );
        cx.lint(
            e,
            finding.suggest(
                "try calling `.next()` instead of `.nth(0)`",
                edit,
                "next()",
                Applicability::Exact,
            ),
        );
    }
}

fn last(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    let ty = cx.ty(m.receiver);
    if !cx.wants(DOUBLE_ENDED_ITERATOR_LAST)
        || matches!(ty.kind(), Kind::Ref(..))
        || cx.std_ty(ty).is_none()
        || !is_double_ended(cx, ty)
        || has_closure(ty)
        || has_own(cx, ty, "last")
    {
        return;
    }
    // `chars().last() == Some(…)` is for another rule.
    let mut around = cx
        .around(e)
        .skip_while(|&e| cx.std_call(e) == Some("Option::unwrap"));
    if around
        .next()
        .is_some_and(|e| matches!(cx.kind(e), ExprKind::Binary(..)))
        && cx.std_call(m.receiver) == Some("str::chars")
    {
        return;
    }
    let item_drops = cx
        .item_ty(ty)
        .is_none_or(|item| cx.has_significant_drop(item) || cx.needs_drop(item));
    let finding = Finding::new(
        DOUBLE_ENDED_ITERATOR_LAST,
        cx.span(e),
        "called `Iterator::last` on a `DoubleEndedIterator`; this will needlessly iterate the entire iterator",
    );
    if item_drops {
        cx.lint(e, finding.help("try `next_back()`"));
        return;
    }
    let finding = match cx
        .local(m.receiver)
        .filter(|&local| !cx.body.local(local).mutable)
    {
        Some(local) => finding.suggest_all(
            "try",
            vec![
                (cx.body.local(local).span.shrink_to_lo(), "mut ".to_owned()),
                (m.name_span, "next_back".to_owned()),
            ],
            Applicability::Exact,
        ),
        None => finding.suggest("try", m.name_span, "next_back", Applicability::Exact),
    };
    cx.lint(e, finding);
}

fn has_closure(ty: Type) -> bool {
    let mut found = false;
    ty.walk(&mut |ty| {
        found |= matches!(
            ty.kind(),
            Kind::Closure(..) | Kind::FnPtr(_) | Kind::Dynamic(..) | Kind::Ref(_, Mutability::Mut)
        )
    });
    found
}

fn count(cx: &BodyCx<'_>, e: ExprId, called: &str, first: Method<'_>) {
    let ty = cx.peel_refs(cx.ty(first.receiver));
    if called == "str::bytes" {
        let base = cx.text_at(first.receiver, Prec::Postfix, cx.span(e));
        cx.replace(
            BYTES_COUNT_TO_LEN,
            e,
            "using long and hard to read `.bytes().count()`",
            "consider calling `.len()` instead",
            format!("{base}.len()"),
        );
        return;
    }
    let (_, method) = called.split_once("::").unwrap_or_default();
    if !matches!(method, "iter" | "iter_mut" | "into_iter" | "drain") {
        return;
    }
    if method == "drain" && !first.args.is_empty() {
        return;
    }
    let what = match cx.std_ty(ty) {
        Some(
            name @ ("Vec" | "VecDeque" | "HashSet" | "HashMap" | "BTreeMap" | "BTreeSet"
            | "LinkedList" | "BinaryHeap"),
        ) => name,
        None if matches!(ty.kind(), Kind::Slice(_)) => "slice",
        None if matches!(ty.kind(), Kind::Array(..)) && ty != cx.ty(first.receiver) => "array",
        _ => return,
    };
    if method == "into_iter"
        && matches!(what, "slice" | "array")
        && matches!(cx.ty(first.receiver).kind(), Kind::Ref(..))
    {
        return;
    }
    let base = cx.text_at(first.receiver, Prec::Postfix, cx.span(e));
    let quoted = if matches!(what, "slice" | "array") {
        what.to_owned()
    } else {
        format!("`{what}`")
    };
    let article = if what == "array" { "an" } else { "a" };
    cx.replace(
        ITER_COUNT,
        e,
        &format!("called `.{method}().count()` on {article} {quoted}"),
        "try",
        format!("{base}.len()"),
    );
}

fn filter_map(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    let f = m.args[0];
    let is_empty = cx.method(m.receiver).is_some_and(
        |before| matches!(cx.kind(before.receiver), ExprKind::Array(es) if es.is_empty()),
    );
    if cx.is_identity(f) && !is_empty {
        let span = cx.call_span(e, &m);
        let message = "use of `filter_map` with an identity function";
        let finding = Finding::new(FILTER_MAP_IDENTITY, span, message);
        cx.lint(
            e,
            finding.suggest("try", span, "flatten()", Applicability::Exact),
        );
        return;
    }
    lines_filter_map_ok(cx, e, m);
    let Some((pat, body)) = cx.closure1(f) else {
        return;
    };
    let body = cx.peel_blocks(body);
    if let Some(then) = cx.std_method(body, "bool::then")
        && cx.wants(FILTER_MAP_BOOL_THEN)
        && let Some(value) = cx.closure0(then.args[0])
        && cx
            .item_ty(cx.ty(m.receiver))
            .is_some_and(|item| cx.is_copy(item))
        && !cx.can_leave(body)
        && !cx.span(body).from_expansion()
    {
        let span = cx.call_span(e, &m);
        let pat = cx.snippet(cx.pat_span(pat));
        let text = format!(
            "filter(|&{pat}| {}).map(|{pat}| {})",
            cx.text_in(then.receiver, span),
            cx.text_in(value, span)
        );
        let message = "usage of `bool::then` in `filter_map`";
        let finding = Finding::new(FILTER_MAP_BOOL_THEN, span, message);
        let help = "use `filter` then `map` instead";
        cx.lint(e, finding.suggest(help, span, text, Applicability::Exact));
        return;
    }
    // Always `Some`, or never a new value.
    if let Some(("Some", _)) = cx.wrapped(body)
        && !cx.can_leave(body)
    {
        let finding = Finding::new(
            UNNECESSARY_FILTER_MAP,
            cx.span(e),
            "this `.filter_map(..)` can be written more simply using `.map(..)`",
        );
        cx.lint(e, finding);
    }
}

/// `x.lines().filter_map(Result::ok)`
fn lines_filter_map_ok(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    if !cx.wants(LINES_FILTER_MAP_OK)
        || !cx.is(cx.ty(m.receiver), "Lines")
        || !cx.msrv(1, 57)
        || cx.std_call(m.receiver) != Some("BufRead::lines")
    {
        return;
    }
    let f = m.args[0];
    let is_ok = cx.std_path(f) == Some("Result::ok")
        || cx.closure1(f).is_some_and(|(pat, body)| {
            cx.std_method(cx.peel_blocks(body), "Result::ok")
                .is_some_and(|ok| {
                    cx.pat_local(pat).is_some() && cx.local(ok.receiver) == cx.pat_local(pat)
                })
        });
    if is_ok {
        let span = cx.call_span(e, &m);
        let finding = Finding::new(
            LINES_FILTER_MAP_OK,
            span,
            format!("`{}()` will run forever if the iterator repeatedly produces an `Err`", m.name),
        )
        .note_at(
            cx.span(m.receiver),
            "this expression returning a `std::io::Lines` may produce an infinite number of `Err` in case of a read error",
        );
        cx.lint(
            e,
            finding.suggest(
                "replace with",
                span,
                "map_while(Result::ok)",
                Applicability::Maybe,
            ),
        );
    }
}

fn suspicious_map(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    let Some(parent) = cx.parent(e) else { return };
    if cx.role(e) != Role::Receiver || cx.std_call(parent) != Some("Iterator::count") {
        return;
    }
    let f = match cx.closure1(m.args[0]) {
        Some((_, body)) => body,
        None => return,
    };
    if cx.ty(f).is_unit() {
        return;
    }
    // Closures that change something may be there for that.
    let changes = crate::tree::any(cx.body, f, &mut |e| {
        matches!(
            cx.kind(e),
            ExprKind::Assign(..) | ExprKind::AssignOp(..) | ExprKind::AddrOf(_, Mutability::Mut, _)
        ) || (cx.types.adjustments.get(&e)).is_some_and(|steps| {
            steps
                .iter()
                .any(|step| matches!(step.kind, urc_ty::typeck::Adjust::Borrow(Mutability::Mut)))
        })
    });
    if !changes {
        let message = "this call to `map()` won't have an effect on the call to `count()`";
        let finding = Finding::new(SUSPICIOUS_MAP, cx.span(parent), message);
        cx.lint(
            parent,
            finding
                .help("make sure you did not confuse `map` with `filter`, `for_each` or `inspect`"),
        );
    }
}

/// `x.fold(false, |a, b| a || f(b))`
fn fold(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    if !cx.wants(UNNECESSARY_FOLD) {
        return;
    }
    let ExprKind::Closure(id) = cx.kind(m.args[1]) else {
        return;
    };
    let closure = &cx.body.closures[id.index()];
    let [(acc, _), (item, _)] = closure.params.as_slice() else {
        return;
    };
    let ExprKind::Binary(op, a, b) = cx.kind(cx.peel_blocks(closure.body)) else {
        return;
    };
    let (Some(acc), Some(item)) = (cx.pat_local(*acc), cx.pat_local(*item)) else {
        return;
    };
    let init = m.args[0];
    let (instead, has_closure) = match op {
        BinOpKind::Or if cx.bool_lit(init) == Some(false) => ("any", true),
        BinOpKind::And if cx.bool_lit(init) == Some(true) => ("all", true),
        BinOpKind::Add if cx.is_lit(init, 0) => ("sum", false),
        BinOpKind::Mul if cx.is_lit(init, 1) => ("product", false),
        _ => return,
    };
    if cx.local(*a) != Some(acc) || cx.uses(*b, acc) || !has_closure && cx.local(*b) != Some(item) {
        return;
    }
    let span = cx.call_span(e, &m);
    let text = match has_closure {
        true => format!(
            "{instead}(|{}| {})",
            cx.body.local(item).name.as_str(),
            cx.text_in(*b, span)
        ),
        false => format!("{instead}::<{}>()", urc_ty::print::ty_to_string(cx.ty(e))),
    };
    let finding = Finding::new(
        UNNECESSARY_FOLD,
        span,
        format!("this `.fold` can be written more succinctly using `.{instead}()`")
            .replace("any()", "any(..)")
            .replace("all()", "all(..)"),
    );
    cx.lint(e, finding.suggest("try", span, text, Applicability::Exact));
}

fn cloned(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    super::clones::cloned_instead_of_copied(cx, e, m);
    let Some(parent) = cx.parent(e).filter(|_| cx.role(e) == Role::Receiver) else {
        return;
    };
    if !cx.wants(ITER_OVEREAGER_CLONED) && !cx.wants(REDUNDANT_ITER_CLONED) {
        return;
    }
    let Some(after) = cx.method(parent) else {
        return;
    };
    let Some(name) = cx
        .std_call(parent)
        .and_then(|name| name.strip_prefix("Iterator::"))
    else {
        return;
    };
    let item = cx.item_ty(cx.ty(e));
    if item.is_none_or(|item| cx.is_copy(item)) || cx.span(parent).from_expansion() {
        return;
    }
    let span = cx.span(parent);
    let base = cx.text_at(m.receiver, Prec::Postfix, span);
    let args: Vec<&str> = after
        .args
        .iter()
        .map(|&arg| cx.text_in(arg, span))
        .collect();
    let args = args.join(", ");
    let text = match name {
        "count" => format!("{base}.count()"),
        "last" | "next" if name == "last" => format!("{base}.last().cloned()"),
        "nth" => format!("{base}.nth({args}).cloned()"),
        "skip" | "take" => format!("{base}.{name}({args}).cloned()"),
        _ => return,
    };
    let (lint, message) = match name {
        "count" => (REDUNDANT_ITER_CLONED, "unneeded cloning of iterator items"),
        _ => (
            ITER_OVEREAGER_CLONED,
            "unnecessarily eager cloning of iterator items",
        ),
    };
    cx.replace_maybe(lint, parent, message, "try", text);
}

fn collect(cx: &BodyCx<'_>, e: ExprId, called: &str, before: Option<Method<'_>>) {
    let ty = cx.ty(e);
    let Some(first) = before else { return };
    match called {
        "Iterator::cloned" | "Iterator::copied" if cx.wants(ITER_CLONED_COLLECT) => {
            if !cx.is(ty, "Vec") || cx.std_call(first.receiver) != Some("slice::iter") {
                return;
            }
            let Some(iter) = cx.method(first.receiver) else {
                return;
            };
            let Some(item) = cx.item_ty(cx.ty(m_receiver(cx, e))) else {
                return;
            };
            let is_same = matches!(*ty.kind(), Kind::Adt(_, args) if args.ty(0) == item);
            let from = cx.peel_refs(cx.ty(iter.receiver));
            let is_slice = match from.kind() {
                Kind::Array(_, len) => len.try_to_usize().is_some(),
                Kind::Slice(_) => true,
                _ => cx.is(from, "Vec") || cx.is(from, "Box"),
            };
            if !is_same || !is_slice {
                return;
            }
            let span = cx.span(e).with_lo(cx.span(iter.receiver).hi);
            let message = format!(
                "called `iter().{}().collect()` on a slice to create a `Vec`. Calling `to_vec()` is both faster and more readable",
                first.name
            );
            let finding = Finding::new(ITER_CLONED_COLLECT, span, message);
            cx.lint(
                e,
                finding.suggest("try", span, ".to_vec()", Applicability::Exact),
            );
        }
        "Iterator::map" if cx.wants(MAP_COLLECT_RESULT_UNIT) => {
            let Some((ok, _)) = super::option::result_types(cx, e).filter(|_| cx.is(ty, "Result"))
            else {
                return;
            };
            let is_unit_map = cx.closure1(first.args[0]).is_some_and(|(_, body)| {
                super::option::result_types(cx, body).is_some_and(|(ok, _)| ok.is_unit())
            });
            if ok.is_unit() && is_unit_map {
                let span = cx.span(e);
                let base = cx.text_at(first.receiver, Prec::Postfix, span);
                let f = cx.text_in(first.args[0], span);
                let message = "`.map().collect()` can be replaced with `.try_for_each()`";
                cx.replace(
                    MAP_COLLECT_RESULT_UNIT,
                    e,
                    message,
                    "try",
                    format!("{base}.try_for_each({f})"),
                );
            }
        }
        "Vec::drain" | "VecDeque::drain" | "BinaryHeap::drain" | "HashSet::drain"
        | "HashMap::drain" | "String::drain" => drain_collect(cx, e, first),
        _ => {}
    }
}

fn m_receiver(cx: &BodyCx<'_>, e: ExprId) -> ExprId {
    cx.method(e).map_or(e, |m| m.receiver)
}

fn drain_collect(cx: &BodyCx<'_>, e: ExprId, first: Method<'_>) {
    if !cx.wants(DRAIN_COLLECT) || !is_whole(cx, first) {
        return;
    }
    let source = cx.ty(first.receiver);
    let (inner, is_ref) = match *source.kind() {
        Kind::Ref(inner, _) => (inner, true),
        _ => (source, false),
    };
    if inner != cx.ty(e) {
        return;
    }
    let span = cx.span(e);
    let base = cx.text_in(first.receiver, span);
    let text = if is_ref {
        format!("std::mem::take({base})")
    } else {
        format!("std::mem::take(&mut {base})")
    };
    let name = cx.std_ty(inner).unwrap_or("collection");
    let message = format!("you seem to be trying to move all elements into a new `{name}`");
    cx.replace(
        DRAIN_COLLECT,
        e,
        &message,
        "consider using `mem::take`",
        text,
    );
}

/// Whether the range that `drain` gets is all there is.
fn is_whole(cx: &BodyCx<'_>, drain: Method<'_>) -> bool {
    let Some(&range) = drain.args.first() else {
        return true;
    };
    let Some(range) = cx.range(range) else {
        return false;
    };
    let starts = range.start.is_none_or(|start| cx.is_lit(start, 0));
    let ends = range.end.is_none_or(|end| {
        !range.closed
            && cx.method(end).is_some_and(|len| {
                len.name == "len" && len.args.is_empty() && cx.same(len.receiver, drain.receiver)
            })
    });
    starts && ends
}

fn drain(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    if cx.wants(CLEAR_WITH_DRAIN)
        && matches!(cx.role(e), Role::Stmt { semi: true })
        && is_whole(cx, m)
    {
        let name = cx
            .std_ty(cx.peel_refs(cx.ty(m.receiver)))
            .unwrap_or("collection");
        let span = cx.call_span(e, &m);
        let finding = Finding::new(
            CLEAR_WITH_DRAIN,
            span,
            format!("`drain` used to clear a `{name}`"),
        );
        cx.lint(
            e,
            finding.suggest("try", span, "clear()", Applicability::Exact),
        );
    }
    if cx.wants(ITER_WITH_DRAIN)
        && cx.role(e) == Role::Receiver
        && is_whole(cx, m)
        && !matches!(cx.ty(m.receiver).kind(), Kind::Ref(..))
        && let Some(local) = cx.local(m.receiver)
        && cx.count_uses(cx.body.value, local) == 1
        && !cx
            .around(e)
            .any(|e| matches!(cx.kind(e), ExprKind::Loop { .. } | ExprKind::Closure(_)))
        && cx
            .parent(e)
            .is_some_and(|parent| cx.std_call(parent) != Some("Iterator::collect"))
    {
        let name = cx.std_ty(cx.ty(m.receiver)).unwrap_or("collection");
        let span = cx.call_span(e, &m);
        let finding = Finding::new(
            ITER_WITH_DRAIN,
            span,
            format!("`drain(..)` used on a `{name}`"),
        );
        cx.lint(
            e,
            finding.suggest("try", span, "into_iter()", Applicability::Maybe),
        );
    }
}

fn extend(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    let ty = cx.peel_refs(cx.ty(m.receiver));
    let arg = m.args[0];
    if cx.is(ty, "Vec")
        && cx.wants(EXTEND_WITH_DRAIN)
        && let Some(drain) = cx.std_method(arg, "Vec::drain")
        && drain.args.first().is_some_and(|&range| {
            cx.range(range)
                .is_some_and(|range| range.start.is_none() && range.end.is_none())
        })
    {
        let span = cx.span(e);
        let source = cx.text_in(drain.receiver, span);
        let is_ref = matches!(cx.ty(drain.receiver).kind(), Kind::Ref(..));
        let text = format!(
            "{}.append({}{source})",
            cx.text_at(m.receiver, Prec::Postfix, span),
            if is_ref { "" } else { "&mut " },
        );
        let message =
            "use of `extend` instead of `append` for adding the full range of a second vector";
        cx.replace(EXTEND_WITH_DRAIN, e, message, "try", text);
    }
    if cx.is(ty, "String")
        && let Some(chars) = cx.std_method(arg, "str::chars")
    {
        let span = cx.span(e);
        let source = cx.text_in(chars.receiver, span);
        let is_str_ref =
            matches!(cx.ty(chars.receiver).kind(), Kind::Ref(ty, _) if *ty == Type::STR);
        let text = format!(
            "{}.push_str({}{source})",
            cx.text_at(m.receiver, Prec::Postfix, span),
            if is_str_ref { "" } else { "&" },
        );
        let message = "calling `.extend(_.chars())`";
        cx.replace(STRING_EXTEND_CHARS, e, message, "try", text);
    }
}

/// `x.get(0)`, `x.get(x.len() - 1)`
fn get(cx: &BodyCx<'_>, e: ExprId, name: &str, m: Method<'_>) {
    if cx.is_lit(m.args[0], 0) {
        let instead = if name.starts_with("slice") {
            "first"
        } else {
            "front"
        };
        let span = cx.span(e);
        let base = cx.text_at(m.receiver, Prec::Postfix, span);
        let message = format!("accessing first element with `{base}.get(0)`");
        cx.replace(GET_FIRST, e, &message, "try", format!("{base}.{instead}()"));
        return;
    }
    if let ExprKind::Binary(BinOpKind::Sub, len, one) = cx.kind(m.args[0])
        && cx.is_lit(*one, 1)
        && let Some(len) = cx.method(*len)
        && len.name == "len"
        && cx.same(len.receiver, m.receiver)
        && cx.is_pure(m.receiver)
    {
        let instead = if name.starts_with("slice") {
            "last"
        } else {
            "back"
        };
        let base = cx.text_at(m.receiver, Prec::Postfix, cx.span(e));
        let message = format!("accessing last element with `{base}.get({base}.len() - 1)`");
        cx.replace(
            GET_LAST_WITH_LEN,
            e,
            &message,
            "try",
            format!("{base}.{instead}()"),
        );
    }
}

fn into_iter(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    let ty = cx.ty_adjusted(m.receiver);
    if let Kind::Ref(inner, mutability) = *ty.kind()
        && cx.wants(INTO_ITER_ON_REF)
    {
        let what = match cx.std_ty(inner) {
            Some(
                name @ ("Vec" | "Option" | "Result" | "BTreeMap" | "BTreeSet" | "VecDeque"
                | "LinkedList" | "BinaryHeap" | "HashSet" | "HashMap" | "PathBuf" | "Path"
                | "Receiver"),
            ) => name,
            Some(_) => return,
            None => match inner.kind() {
                Kind::Slice(_) => "slice",
                Kind::Array(..) => "array",
                _ => return,
            },
        };
        let instead = if mutability == Mutability::Mut {
            "iter_mut"
        } else {
            "iter"
        };
        let kind = if what == "Path" || what == "PathBuf" {
            "std::path::Path"
        } else {
            what
        };
        let finding = Finding::new(
            INTO_ITER_ON_REF,
            m.name_span,
            format!(
                "this `.into_iter()` call is equivalent to `.{instead}()` and will not consume the `{kind}`"
            ),
        );
        cx.lint(
            e,
            finding.suggest("call directly", m.name_span, instead, Applicability::Exact),
        );
    }
}

/// `any`/`all` after `map`, and the like.
fn any_all(
    cx: &BodyCx<'_>,
    e: ExprId,
    name: &str,
    called: &str,
    before: Option<Method<'_>>,
    m: Method<'_>,
) {
    if called == "Iterator::map"
        && let Some(map) = before
        && !cx.span(map.args[0]).from_expansion()
        && cx.span(map.receiver).ctxt == cx.span(e).ctxt
        && cx.is_identity(m.args[0])
    {
        let f = cx.text_in(map.args[0], cx.span(e));
        let message = format!("usage of `.map(...).{name}(identity)`");
        let help = format!("use `.{name}(...)` instead");
        cx.merge_calls(
            MAP_ALL_ANY_IDENTITY,
            e,
            &map,
            &message,
            &help,
            format!("{name}({f})"),
        );
    }
}

/// `x.iter().any(|y| *y == z)`
fn manual_contains(
    cx: &BodyCx<'_>,
    e: ExprId,
    name: &str,
    called: &str,
    before: Option<Method<'_>>,
    m: Method<'_>,
) {
    if name != "any" || called != "slice::iter" || !cx.wants(MANUAL_CONTAINS) {
        return;
    }
    let Some(iter) = before else { return };
    let Some((pat, body)) = cx.closure1(m.args[0]) else {
        return;
    };
    let ExprKind::Binary(BinOpKind::Eq, a, b) = cx.kind(cx.peel_blocks(body)) else {
        return;
    };
    let (local, derefs) = match cx.pat(pat) {
        PatKind::Ref(inner, _) => (cx.pat_local(*inner), 0),
        _ => (cx.pat_local(pat), 1),
    };
    let Some(local) = local else { return };
    let is_item = |e: ExprId| match cx.kind(e) {
        ExprKind::Unary(UnOp::Deref, inner) if derefs == 1 => cx.local(*inner) == Some(local),
        _ => derefs == 0 && cx.local(e) == Some(local),
    };
    let value = match (is_item(*a), is_item(*b)) {
        (true, false) => *b,
        (false, true) => *a,
        _ => return,
    };
    let element = match *cx.ty_adjusted(iter.receiver).kind() {
        Kind::Ref(slice, _) => match *slice.kind() {
            Kind::Slice(element) => element,
            _ => return,
        },
        _ => return,
    };
    if cx.uses(value, local) || !cx.is_pure(value) || cx.ty(value) != element {
        return;
    }
    let span = cx.span(e);
    let value = match cx.kind(value) {
        ExprKind::Unary(UnOp::Deref, inner) if matches!(cx.ty(*inner).kind(), Kind::Ref(..)) => {
            cx.text_in(*inner, span).to_owned()
        }
        _ => format!("&{}", cx.text_at(value, Prec::Prefix, span)),
    };
    let base = cx.text_at(iter.receiver, Prec::Postfix, span);
    cx.replace(
        MANUAL_CONTAINS,
        e,
        "`contains()` instead of `iter().any()` is more efficient",
        "try",
        format!("{base}.contains({value})"),
    );
}

/// `(0..x.len()).zip(x.iter())`
fn zip(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    if let Some(range) = cx.range(m.args[0])
        && let (Some(start), Some(end), false) = (range.start, range.end, range.closed)
        && cx.is_lit(start, 0)
        && let Some(iter) = cx.std_method(m.receiver, "slice::iter")
        && let Some(len) = cx.method(end)
        && len.name == "len"
        && cx.same(len.receiver, iter.receiver)
    {
        let base = cx.text_at(iter.receiver, Prec::Postfix, cx.span(e));
        let finding = Finding::new(
            RANGE_ZIP_WITH_LEN,
            cx.span(e),
            "using `.zip()` with a range and `.len()`",
        );
        let text = format!("{base}.iter().enumerate()");
        cx.lint(
            e,
            finding.suggest("try", cx.span(e), text, Applicability::Maybe),
        );
    }
}

fn sort_primitive(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    let element = match *cx.ty_adjusted(m.receiver).kind() {
        Kind::Ref(slice, _) => match *slice.kind() {
            Kind::Slice(element) => element,
            _ => return,
        },
        _ => return,
    };
    fn is_primitive(ty: Type) -> bool {
        match *ty.kind() {
            Kind::Bool | Kind::Char | Kind::Int(_) | Kind::Uint(_) | Kind::Str => true,
            Kind::Slice(ty) | Kind::Array(ty, _) | Kind::Ref(ty, _) => is_primitive(ty),
            Kind::Tuple(types) => types.as_slice().iter().all(|&ty| is_primitive(ty)),
            _ => false,
        }
    }
    if is_primitive(element) {
        let base = cx.text_at(m.receiver, Prec::Postfix, cx.span(e));
        let name = urc_ty::print::ty_to_string(element);
        let finding = Finding::new(
            STABLE_SORT_PRIMITIVE,
            cx.span(e),
            format!("used `sort` on primitive type `{name}`"),
        )
        .suggest("try", cx.span(e), format!("{base}.sort_unstable()"), Applicability::Exact)
        .note("an unstable sort typically performs faster without any observable difference for this data type");
        cx.lint(e, finding);
    }
}

/// `x.sort_by(|a, b| a.f().cmp(&b.f()))`
fn sort_by(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    if !cx.wants(UNNECESSARY_SORT_BY) {
        return;
    }
    let ExprKind::Closure(id) = cx.kind(m.args[0]) else {
        return;
    };
    let closure = &cx.body.closures[id.index()];
    let [(a, _), (b, _)] = closure.params.as_slice() else {
        return;
    };
    let (Some(a), Some(b)) = (cx.pat_local(*a), cx.pat_local(*b)) else {
        return;
    };
    let body = cx.peel_blocks(closure.body);
    let Some(cmp) = cx.std_method(body, "Ord::cmp") else {
        return;
    };
    if cx.span(body).from_expansion() {
        return;
    }
    let right = cx.peel_refs_of(cmp.args[0]);
    let left = cx.peel_refs_of(cmp.receiver);
    let (x, y) = match (cx.uses(left, a), cx.uses(left, b)) {
        (true, false) => (a, b),
        (false, true) => (b, a),
        _ => return,
    };
    if !mirrored(cx, left, right, x, y) {
        return;
    }
    let is_reversed = x == b;
    let unstable = if m.name.contains("unstable") {
        "_unstable"
    } else {
        ""
    };
    let span = cx.span(e);
    let base = cx.text_at(m.receiver, Prec::Postfix, span);
    if cx.local(left).is_some() {
        if is_reversed || !cx.implements(cx.peel_refs(cx.ty(left)), "Ord") {
            return;
        }
        let message = "consider using `sort`";
        cx.replace(
            UNNECESSARY_SORT_BY,
            e,
            message,
            "try",
            format!("{base}.sort{unstable}()"),
        );
        return;
    }
    // The key can't borrow from the element.
    if cx.may_borrow(cx.ty(left))
        || !cx.is_copy(cx.ty(left))
            && !matches!(
                cx.kind(left),
                ExprKind::MethodCall { .. } | ExprKind::Call(..)
            )
    {
        return;
    }
    let name = cx.body.local(x).name.as_str();
    let key = cx.text_in(left, span);
    let key = if is_reversed {
        format!("std::cmp::Reverse({key})")
    } else {
        key.to_owned()
    };
    let message = "consider using `sort_by_key`";
    cx.replace(
        UNNECESSARY_SORT_BY,
        e,
        message,
        "try",
        format!("{base}.sort{unstable}_by_key(|{name}| {key})"),
    );
}

/// Whether `right` is `left` with `y` for `x`.
fn mirrored(cx: &BodyCx<'_>, left: ExprId, right: ExprId, x: LocalId, y: LocalId) -> bool {
    match (cx.kind(left), cx.kind(right)) {
        (
            ExprKind::MethodCall {
                receiver: r,
                segment: s,
                args: a,
            },
            ExprKind::MethodCall {
                receiver: q,
                segment: t,
                args: b,
            },
        ) => {
            s.ident.name == t.ident.name
                && a.len() == b.len()
                && mirrored(cx, *r, *q, x, y)
                && a.iter().zip(b).all(|(&a, &b)| mirrored(cx, a, b, x, y))
        }
        (ExprKind::Field(a, f), ExprKind::Field(b, g)) => {
            f.name == g.name && mirrored(cx, *a, *b, x, y)
        }
        (ExprKind::Unary(o, a), ExprKind::Unary(p, b)) => o == p && mirrored(cx, *a, *b, x, y),
        (ExprKind::AddrOf(_, _, a), ExprKind::AddrOf(_, _, b)) => mirrored(cx, *a, *b, x, y),
        (ExprKind::Call(f, a), ExprKind::Call(g, b)) => {
            cx.same(*f, *g)
                && a.len() == b.len()
                && a.iter().zip(b).all(|(&a, &b)| mirrored(cx, a, b, x, y))
        }
        (ExprKind::Lit(_), ExprKind::Lit(_)) => cx.same(left, right),
        (ExprKind::Path(_), ExprKind::Path(_)) => match cx.local(left) {
            Some(local) if local == x => cx.local(right) == Some(y),
            _ => cx.same(left, right) && cx.local(right) != Some(y),
        },
        _ => false,
    }
}
