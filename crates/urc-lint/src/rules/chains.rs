//! What iterators are made of and end in. After clippy's `infinite_iter`, `ranges`,
//! `manual_retain`, `default_instead_of_iter_empty` and `methods::{filter_map, manual_try_fold,
//! manual_repeat_n, iter_kv_map, iter_out_of_bounds, by_ref_peekable_peek,
//! chunks_exact_to_as_chunks, unnecessary_filter_map, manual_inspect}`.

use crate::consts::Value;
use crate::cx::{BodyCx, Method, Prec};
use crate::diag::{Applicability, Finding};
use crate::lint::*;
use crate::tree::{Role, SpanExt};
use urc_hir::*;
use urc_ty::TyKind as Kind;

pub fn method(cx: &BodyCx<'_>, e: ExprId) {
    let (Some(name), Some(m)) = (cx.std_call(e), cx.method(e)) else {
        return;
    };
    match name {
        "Iterator::map" | "Option::map" => {
            filter_then_map(cx, e, m, name == "Option::map");
            keys_or_values(cx, e, m);
            inspect(cx, e, m);
        }
        "Result::map" | "Option::map_err" | "Result::map_err" => inspect(cx, e, m),
        "Iterator::flat_map" | "Iterator::filter_map" => keys_or_values(cx, e, m),
        "Iterator::find_map" => find_map(cx, e, m),
        "Iterator::fold" => try_fold(cx, e, m),
        "Iterator::take" => {
            repeat_n(cx, e, m);
            out_of_bounds(cx, e, m, false);
        }
        "Iterator::skip" => out_of_bounds(cx, e, m, true),
        "Peekable::peek" => peek(cx, e, m),
        "slice::chunks_exact" | "slice::chunks_exact_mut" => {
            let size = m.args[0];
            let is_known = matches!(cx.constant(size), Some(Value::Int(size)) if size > 0);
            if is_known && !meets_others(cx, e) && cx.msrv(1, 88) && !cx.span(e).from_expansion() {
                let name = m.name;
                let message = format!("using `{name}` with a constant chunk size");
                let new = name.replace("chunks_exact", "as_chunks");
                let size = cx.text_in(size, cx.span(e));
                let size = if size.chars().all(char::is_alphanumeric) {
                    size.to_owned()
                } else {
                    format!("{{ {size} }}")
                };
                let finding = Finding::new(CHUNKS_EXACT_TO_AS_CHUNKS, cx.call_span(e, &m), message);
                cx.lint(
                    e,
                    finding.help(format!("consider using `{new}::<{size}>()` instead")),
                );
            }
        }
        _ => {}
    }
    infinite(cx, e, m);
}

/// `filter(|x| f(x).is_some()).map(|x| f(x).unwrap())`
fn filter_then_map(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>, on_option: bool) {
    let Some(filter) = cx.method(m.receiver) else {
        return;
    };
    let (name, lint) = match cx.std_call(m.receiver) {
        Some("Iterator::filter" | "Option::filter") => ("filter", MANUAL_FILTER_MAP),
        Some("Iterator::find") => ("find", MANUAL_FIND_MAP),
        _ => return,
    };
    if cx.span(e).from_expansion() {
        return;
    }
    let span = cx.span(e).with_lo(filter.name_span.lo);
    // Whether what comes in is `Some`, and what's in it.
    let is_there = |f: ExprId| match cx.std_path(f) {
        Some("Option::is_some") => Some("Some"),
        Some("Result::is_ok") => Some("Ok"),
        _ => {
            let (pat, body) = cx.closure1(f)?;
            let body = cx.peel_blocks(body);
            let which = match cx.std_call(body)? {
                "Option::is_some" => "Some",
                "Result::is_ok" => "Ok",
                _ => return None,
            };
            let m = cx.method(body)?;
            (cx.pat_local(pat).is_some() && cx.local(m.receiver) == cx.pat_local(pat))
                .then_some(which)
        }
    };
    let is_unwrap = |f: ExprId| match cx.std_path(f) {
        Some("Option::unwrap" | "Result::unwrap") => true,
        _ => cx.closure1(f).is_some_and(|(pat, body)| {
            let body = cx.peel_blocks(body);
            matches!(cx.std_call(body), Some("Option::unwrap" | "Result::unwrap"))
                && cx.method(body).is_some_and(|m| {
                    cx.pat_local(pat).is_some() && cx.local(m.receiver) == cx.pat_local(pat)
                })
        }),
    };
    if name == "filter"
        && let Some(which) = is_there(filter.args[0])
        && is_unwrap(m.args[0])
    {
        // An `Option` of a `Result` has no `flatten`.
        if on_option && which == "Ok" {
            return;
        }
        let lint = if which == "Some" {
            OPTION_FILTER_MAP
        } else {
            RESULT_FILTER_MAP
        };
        let message = format!("`filter` for `{which}` followed by `unwrap`");
        let finding = Finding::new(lint, span, message);
        cx.lint(
            e,
            finding.suggest(
                "consider using `flatten` instead",
                span,
                "flatten()",
                Applicability::Exact,
            ),
        );
        return;
    }
    if on_option && name == "filter" || !cx.wants(lint) {
        return;
    }
    let (Some((test_pat, test)), Some((pat, value))) =
        (cx.closure1(filter.args[0]), cx.closure1(m.args[0]))
    else {
        return;
    };
    let (test_pat, is_peeled) = match cx.pat(test_pat) {
        PatKind::Ref(inner, _) => (*inner, true),
        _ => (test_pat, false),
    };
    let (Some(tested), Some(param)) = (cx.pat_local(test_pat), cx.pat_local(pat)) else {
        return;
    };
    let (test, value) = (cx.peel_blocks(test), cx.peel_blocks(value));
    let (Some(test), Some(unwrap)) = (
        cx.method(test)
            .filter(|_| matches!(cx.std_call(test), Some("Option::is_some" | "Result::is_ok"))),
        cx.method(value).filter(|_| {
            matches!(
                cx.std_call(value),
                Some(
                    "Option::unwrap"
                        | "Option::expect"
                        | "Option::unwrap_or"
                        | "Result::unwrap"
                        | "Result::expect"
                        | "Result::unwrap_or"
                )
            )
        }),
    ) else {
        return;
    };
    let matches = |a: ExprId, b: ExprId| {
        let normal = |e: ExprId, local: LocalId| {
            let mut text = cx.text(e).to_owned();
            let mut uses = Vec::new();
            let mut is_plain = true;
            crate::tree::any(cx.body, e, &mut |e| {
                is_plain &= !cx.span(e).from_expansion();
                if cx.local(e) == Some(local) {
                    let star = cx.parent(e).filter(|&p| {
                        matches!(cx.kind(p), ExprKind::Unary(UnOp::Deref, _)) && !cx.is_made_up(p)
                    });
                    let is_receiver = matches!(
                        cx.parent(e).map(|p| cx.kind(p)),
                        Some(ExprKind::Field(..) | ExprKind::MethodCall { .. })
                    ) && !matches!(cx.role(e), Role::Arg(_));
                    is_plain &= local != tested || is_peeled || star.is_some() || is_receiver;
                    uses.push(cx.span(star.unwrap_or(e)));
                }
                false
            });
            let start = cx.span(e).lo;
            uses.sort_by_key(|span| std::cmp::Reverse(span.lo));
            for span in uses {
                // The star can be before all of it.
                let from = span.lo.checked_sub(start)?;
                text.replace_range(from as usize..(span.hi - start) as usize, "_");
            }
            is_plain.then(|| text.split_whitespace().collect::<String>())
        };
        normal(a, tested).is_some_and(|a| normal(b, param) == Some(a))
    };
    let mut same = unwrap.receiver;
    while !matches(test.receiver, same) {
        let Some(m) = cx.method(same).filter(|m| {
            m.args.is_empty()
                && matches!(
                    m.name,
                    "as_ref"
                        | "as_mut"
                        | "as_deref"
                        | "as_deref_mut"
                        | "copied"
                        | "cloned"
                        | "clone"
                )
        }) else {
            return;
        };
        same = m.receiver;
    }
    if !crate::same::Same::without_effects(cx).exprs(same, same) && cx.can_leave(same) {
        return;
    }
    let ok = if cx.is(cx.peel_refs(cx.ty(unwrap.receiver)), "Result") {
        ".ok()"
    } else {
        ""
    };
    let new = format!("{name}_map");
    let pat = cx.snippet(cx.pat_span(pat));
    let text = format!(
        "{new}(|{pat}| {}{ok})",
        cx.text_at(unwrap.receiver, Prec::Postfix, cx.span(e))
    );
    let message = format!("`{name}(..).map(..)` can be simplified as `{new}(..)`");
    cx.lint(
        e,
        Finding::new(lint, span, message).suggest("try", span, text, Applicability::Exact),
    );
}

/// `map.iter().map(|(k, _)| k)`
fn keys_or_values(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    let Some(all) = cx.method(m.receiver) else {
        return;
    };
    let ty = cx.ty(all.receiver);
    let of = cx.peel_refs(ty);
    let (Some(called), true) = (
        cx.std_call(m.receiver),
        cx.is(of, "HashMap") || cx.is(of, "BTreeMap"),
    ) else {
        return;
    };
    let prefix = match called.rsplit("::").next() {
        Some("iter") => "",
        Some("iter_mut") => "mut",
        // Of a reference that's `iter`.
        Some("into_iter") if !matches!(ty.kind(), Kind::Ref(..)) => "into_",
        _ => return,
    };
    if prefix == "into_" && !cx.msrv(1, 54) || !cx.wants(ITER_KV_MAP) || cx.span(e).from_expansion()
    {
        return;
    }
    let Some((pat, body)) = cx.closure1(m.args[0]) else {
        return;
    };
    let PatKind::Tuple { pats, .. } = cx.pat(pat) else {
        return;
    };
    let &[key, value] = pats.as_slice() else {
        return;
    };
    let is_unused = |p: PatId| match cx.pat(p) {
        PatKind::Wild => true,
        _ => cx.binding(p).is_some_and(|(local, _)| {
            cx.body.local(local).name.as_str().starts_with('_') && !cx.uses(body, local)
        }),
    };
    let (kind, bound) = match (is_unused(key), is_unused(value)) {
        (true, false) => ("value", value),
        (false, true) if prefix != "mut" => ("key", key),
        _ => return,
    };
    let method = match prefix {
        "mut" => "values_mut".to_owned(),
        _ => format!("{prefix}{kind}s"),
    };
    let span = cx.span(e);
    let receiver = cx.text_at(all.receiver, Prec::Postfix, span);
    let is_whole = m.name == "map"
        && cx.pat_local(bound).is_some()
        && cx.local(cx.peel_blocks(body)) == cx.pat_local(bound);
    let text = match is_whole {
        true => format!("{receiver}.{method}()"),
        false => format!(
            "{receiver}.{method}().{}(|{}| {})",
            m.name,
            cx.snippet(cx.pat_span(bound)),
            cx.text_in(body, span)
        ),
    };
    cx.replace(
        ITER_KV_MAP,
        e,
        &format!("iterating on a map's {kind}s"),
        "try",
        text,
    );
}

/// `map(|x| { println!("{x}"); x })`
fn inspect(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    if !cx.wants(MANUAL_INSPECT) || m.name_span.from_expansion() {
        return;
    }
    if !cx
        .std_call(e)
        .is_some_and(|name| name.starts_with("Iterator"))
        && !cx.msrv(1, 76)
    {
        return;
    }
    let Some((pat, body)) = cx.closure1(m.args[0]) else {
        return;
    };
    let Some(local) = cx.pat_local(pat) else {
        return;
    };
    let ExprKind::Block(block, None) = cx.kind(body) else {
        return;
    };
    let Some(tail) = block
        .tail
        .filter(|&tail| cx.local(tail) == Some(local) && !cx.is_adjusted(tail))
    else {
        return;
    };
    if block.stmts.is_empty() || cx.body.local(local).mutable {
        return;
    }
    let ty = cx.types.local_tys[local.index()];
    if ty.has_infer() || !cx.is_freeze(ty) {
        return;
    }
    // Only reads of it; the rest would need other borrows.
    let mut edits = Vec::new();
    let mut is_fine = true;
    let mut needs_ref = false;
    crate::tree::any(cx.body, body, &mut |u| {
        is_fine &= !matches!(cx.kind(u), ExprKind::Return(_) | ExprKind::Closure(_));
        if cx.local(u) != Some(local) || u == tail {
            return false;
        }
        let parent = cx.parent(u);
        match parent.map(|p| cx.kind(p)) {
            Some(ExprKind::AddrOf(BorrowKind::Ref, Mutability::Not, _))
                if !cx.span(u).from_expansion() =>
            {
                let p = cx.span(parent.unwrap_or(u));
                edits.push((p.with_hi(cx.span(u).lo), String::new()));
            }
            Some(ExprKind::MethodCall { .. }) if cx.role(u) == Role::Receiver => {
                let steps = cx.types.adjustments.get(&u).into_iter().flatten();
                let is_mut = steps.into_iter().any(|step| {
                    matches!(step.kind, urc_ty::typeck::Adjust::Borrow(Mutability::Mut))
                });
                let is_borrowed = matches!(cx.ty_adjusted(u).kind(), Kind::Ref(_, Mutability::Not));
                is_fine &= !is_mut && (is_borrowed || cx.is_copy(cx.ty(u)));
            }
            Some(ExprKind::FormatArgs(_)) => {}
            Some(ExprKind::Field(..)) => {
                let outer = parent.unwrap_or(u);
                is_fine &= cx.is_copy(cx.ty(outer)) && cx.role(outer) != Role::Left;
            }
            _ => {
                needs_ref = true;
                is_fine &= cx.is_copy(ty)
                    && !matches!(parent.map(|p| cx.kind(p)), Some(ExprKind::AddrOf(..)));
            }
        }
        false
    });
    if !is_fine {
        return;
    }
    if needs_ref {
        edits = vec![(cx.pat_span(pat).shrink_to_lo(), "&".to_owned())];
    }
    let new = if m.name == "map" {
        "inspect"
    } else {
        "inspect_err"
    };
    let gap = cx.span(tail).lo - {
        let before = cx.snippet(cx.span(body).with_hi(cx.span(tail).lo));
        (before.len() - before.trim_end().len()) as u32
    };
    edits.push((m.name_span, new.to_owned()));
    edits.push((cx.span(tail).with_lo(gap), String::new()));
    let finding = Finding::new(
        MANUAL_INSPECT,
        m.name_span,
        format!("using `{}` over `{new}`", m.name),
    );
    cx.lint(e, finding.suggest_all("try", edits, Applicability::Maybe));
}

fn option_of(ty: urc_ty::Ty) -> Option<urc_ty::Ty> {
    match ty.kind() {
        Kind::Adt(_, args) => args.as_slice().first()?.as_ty(),
        _ => None,
    }
}

fn find_map(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    if !cx.wants(UNNECESSARY_FIND_MAP) {
        return;
    }
    let Some((pat, body)) = cx.closure1(m.args[0]) else {
        return;
    };
    if cx.can_leave(body) {
        return;
    }
    // What all the ways through it end in.
    #[derive(Default)]
    struct Ends {
        changes: bool,
        filters: bool,
        is_known: bool,
    }
    fn ends(cx: &BodyCx<'_>, e: ExprId, param: Option<LocalId>, out: &mut Ends) {
        let e = cx.peel_blocks(e);
        if cx.is_none(e) {
            out.filters = true;
            return;
        }
        if let Some(("Some", inner)) = cx.wrapped(e) {
            out.changes |= param.is_none() || cx.local(inner) != param;
            return;
        }
        match cx.kind(e) {
            ExprKind::Block(block, None) => match block.tail {
                Some(tail) => ends(cx, tail, param, out),
                None => out.is_known = false,
            },
            ExprKind::If {
                then,
                els: Some(els),
                ..
            } => {
                ends(cx, *then, param, out);
                ends(cx, *els, param, out);
            }
            ExprKind::Match {
                arms,
                source: MatchSource::Normal,
                ..
            } => {
                arms.iter().for_each(|arm| ends(cx, arm.body, param, out));
            }
            ExprKind::MethodCall { args, .. } if cx.std_call(e) == Some("bool::then_some") => {
                out.filters = true;
                out.changes |= param.is_none() || cx.local(args[0]) != param;
            }
            _ => out.is_known = false,
        }
    }
    let mut found = Ends {
        is_known: true,
        ..Ends::default()
    };
    ends(cx, body, cx.pat_local(pat), &mut found);
    let instead = match (found.is_known, found.changes, found.filters) {
        (true, true, false) => "map(..).next()",
        (true, false, true) if option_of(cx.ty(e)) == cx.item_ty(cx.ty(m.receiver)) => "find(..)",
        _ => return,
    };
    let message = format!("this `.find_map(..)` can be written more simply using `.{instead}`");
    cx.lint(e, Finding::new(UNNECESSARY_FIND_MAP, cx.span(e), message));
}

/// `fold(Some(0), |acc, x| …)`
fn try_fold(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    let ty = cx.ty(m.args[0]);
    let ExprKind::Closure(_) = cx.kind(m.args[1]) else {
        return;
    };
    let ExprKind::Call(f, args) = cx.kind(m.args[0]) else {
        return;
    };
    let is_ctor = cx.path_def(*f).is_some_and(|def| {
        matches!(
            cx.hir.def_kind(def),
            DefKind::Ctor(..) | DefKind::Variant | DefKind::Struct
        )
    });
    if !cx.implements(ty, "Try") || !is_ctor || !cx.msrv(1, 27) || cx.span(e).from_expansion() {
        return;
    }
    let init = match args.as_slice() {
        [one] => cx.text_in(*one, cx.span(e)),
        _ => "...",
    };
    let text = cx.text_in(m.args[1], cx.span(e));
    let params = text
        .char_indices()
        .filter(|(_, c)| *c == '|')
        .nth(1)
        .map_or("..", |(at, _)| &text[..=at]);
    let span = cx.call_span(e, &m);
    let finding = Finding::new(
        MANUAL_TRY_FOLD,
        span,
        "usage of `Iterator::fold` on a type that implements `Try`",
    );
    let text = format!("try_fold({init}, {params} ...)");
    cx.lint(
        e,
        finding.suggest(
            "use `try_fold` instead",
            span,
            text,
            Applicability::Placeholders,
        ),
    );
}

/// Whether the type of an expression has to be that of others.
fn meets_others(cx: &BodyCx<'_>, e: ExprId) -> bool {
    matches!(
        cx.role(e),
        Role::Tail | Role::Then | Role::Else | Role::Arm | Role::Body | Role::Return | Role::Break
    )
}

fn repeat_n(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    if cx.std_call(m.receiver) != Some("iter::repeat")
        && cx.std_call(m.receiver) != Some("repeat::repeat")
    {
        return;
    }
    let ExprKind::Call(_, args) = cx.kind(m.receiver) else {
        return;
    };
    if !cx.msrv(1, 82) || meets_others(cx, e) || cx.span(e).from_expansion() {
        return;
    }
    let (item, count) = (
        cx.text_in(args[0], cx.span(e)),
        cx.text_in(m.args[0], cx.span(e)),
    );
    let text = format!("{}::iter::repeat_n({item}, {count})", cx.std());
    let message = "this `repeat().take()` can be written more concisely";
    cx.replace(
        MANUAL_REPEAT_N,
        e,
        message,
        "consider using `repeat_n()` instead",
        text,
    );
}

/// How many items an iterator has, if it's made there.
fn count(cx: &BodyCx<'_>, iter: ExprId) -> Option<u64> {
    if let ExprKind::Call(..) = cx.kind(iter) {
        return match cx.std_call(iter)? {
            name if name.ends_with("::once") => Some(1),
            name if name.ends_with("::empty") => Some(0),
            _ => None,
        };
    }
    let m = cx
        .method(iter)
        .filter(|m| matches!(m.name, "iter" | "iter_mut" | "into_iter"))?;
    cx.std_call(iter)?;
    let of = cx.peel_refs_of(m.receiver);
    if let Kind::Array(_, len) = cx.peel_refs(cx.ty(m.receiver)).kind() {
        return len.try_to_usize();
    }
    if super::methods::strings::macro_name(cx, of) == Some("vec") {
        let mut found = None;
        crate::tree::any(cx.body, of, &mut |e| {
            if let ExprKind::Array(items) = cx.kind(e) {
                found = Some(items.len() as u64);
            }
            if let ExprKind::Call(_, args) = cx.kind(e)
                && cx.std_call(e) == Some("vec::from_elem")
            {
                found = match cx.constant(args[1]) {
                    Some(Value::Int(n)) => u64::try_from(n).ok(),
                    _ => None,
                };
            }
            found.is_some()
        });
        return found;
    }
    None
}

fn out_of_bounds(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>, is_skip: bool) {
    if !cx.wants(ITER_OUT_OF_BOUNDS) {
        return;
    }
    let Some(Value::Int(n)) = cx.constant(cx.initializer(m.args[0])) else {
        return;
    };
    let Some(count) = count(cx, m.receiver) else {
        return;
    };
    if n <= i128::from(count) {
        return;
    }
    let (message, note) = match is_skip {
        true => (
            "this `.skip()` call skips more items than the iterator will produce",
            "this operation is useless and will create an empty iterator",
        ),
        false => (
            "this `.take()` call takes more items than the iterator will produce",
            "this operation is useless and the returned iterator will simply yield the same items",
        ),
    };
    cx.lint(
        e,
        Finding::new(ITER_OUT_OF_BOUNDS, cx.span(e), message).note(note),
    );
}

fn peek(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    let Some(peekable) = cx.std_method(m.receiver, "Iterator::peekable") else {
        return;
    };
    let Some(by_ref) = cx.std_method(peekable.receiver, "Iterator::by_ref") else {
        return;
    };
    let message = "calling `.by_ref().peekable().peek()` will advance the underlying iterator and consume its first output";
    let mut finding = Finding::new(BY_REF_PEEKABLE_PEEK, cx.span(e), message);
    if cx.implements(cx.peel_refs(cx.ty(by_ref.receiver)), "Clone")
        && !by_ref.name_span.from_expansion()
    {
        let span = cx.span(e).with_lo(cx.span(by_ref.receiver).hi);
        let help = "to peek the first item without advancing the underlying iterator, use";
        finding = finding.suggest(help, span, ".clone().next().as_ref()", Applicability::Maybe);
    }
    cx.lint(e, finding);
}

#[derive(Clone, Copy, PartialEq, PartialOrd)]
enum End {
    Certain,
    Possible,
    Never,
}

/// Whether an iterator ends.
fn end(cx: &BodyCx<'_>, e: ExprId) -> End {
    let least = |a: End, b: End| if a < b { a } else { b };
    let most = |a: End, b: End| if a > b { a } else { b };
    if let Some(range) = cx.range(e) {
        return if range.end.is_none() && range.start.is_some() {
            End::Never
        } else {
            End::Certain
        };
    }
    match cx.kind(e) {
        ExprKind::MethodCall {
            receiver,
            segment,
            args,
        } => {
            if !cx
                .std_call(e)
                .is_some_and(|name| name.starts_with("Iterator::"))
            {
                return End::Certain;
            }
            match segment.ident.as_str() {
                "cycle" => End::Never,
                "zip" => least(end(cx, *receiver), end(cx, args[0])),
                "chain" => most(end(cx, *receiver), end(cx, args[0])),
                "map" | "by_ref" | "cloned" | "rev" | "enumerate" | "peekable" | "fuse"
                | "skip" | "filter" | "filter_map" | "flat_map" => end(cx, *receiver),
                "take_while" | "scan" => least(end(cx, *receiver), End::Possible),
                _ => End::Certain,
            }
        }
        ExprKind::Block(block, None) => block.tail.map_or(End::Certain, |tail| end(cx, tail)),
        ExprKind::AddrOf(BorrowKind::Ref, _, inner) => end(cx, *inner),
        ExprKind::Call(..) if matches!(cx.std_call(e), Some("repeat::repeat" | "iter::repeat")) => {
            End::Never
        }
        _ => End::Certain,
    }
}

fn infinite(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    if !cx.wants(INFINITE_ITER) && !cx.wants(MAYBE_INFINITE_ITER)
        || !cx
            .std_call(e)
            .is_some_and(|name| name.starts_with("Iterator::"))
    {
        return;
    }
    let end = match m.name {
        "count" | "fold" | "for_each" | "partition" | "max" | "max_by" | "max_by_key" | "min"
        | "min_by" | "min_by_key" | "sum" | "product" => end(cx, m.receiver),
        "find" | "rfind" | "position" | "rposition" | "any" | "all" => match end(cx, m.receiver) {
            End::Certain => End::Certain,
            _ => End::Possible,
        },
        "last" if !cx.implements(cx.ty(m.receiver), "DoubleEndedIterator") => end(cx, m.receiver),
        "collect"
            if matches!(
                cx.std_ty(cx.ty(e)),
                Some(
                    "BinaryHeap"
                        | "BTreeMap"
                        | "BTreeSet"
                        | "HashMap"
                        | "HashSet"
                        | "LinkedList"
                        | "Vec"
                        | "VecDeque"
                )
            ) =>
        {
            end(cx, m.receiver)
        }
        _ => return,
    };
    let (lint, message) = match end {
        End::Certain => return,
        End::Possible => (MAYBE_INFINITE_ITER, "possible infinite iteration detected"),
        End::Never => (INFINITE_ITER, "infinite iteration detected"),
    };
    cx.lint(e, Finding::new(lint, cx.span(e), message));
}

/// `5..0`
pub fn range(cx: &BodyCx<'_>, e: ExprId) {
    if !cx.wants(REVERSED_EMPTY_RANGES) || cx.is_made_up(e) {
        return;
    }
    let Some(range) = cx.range(e) else { return };
    let (Some(start), Some(end)) = (range.start, range.end) else {
        return;
    };
    if !matches!(cx.ty(start).kind(), Kind::Int(_) | Kind::Uint(_)) {
        return;
    }
    let (Some(Value::Int(from)), Some(Value::Int(to))) = (cx.constant(start), cx.constant(end))
    else {
        return;
    };
    let is_equal = from == to;
    if from < to || is_equal && range.closed {
        return;
    }
    // Where it's in the index, even as a part of it.
    let mut at = e;
    while let Some(parent) = cx.parent(at) {
        if let ExprKind::Index(_, index, _) = cx.kind(parent) {
            if *index == at && !is_equal {
                let message =
                    "this range is reversed and using it to index a slice will panic at run-time";
                cx.lint(e, Finding::new(REVERSED_EMPTY_RANGES, cx.span(e), message));
            }
            return;
        }
        if !matches!(cx.kind(parent), ExprKind::Block(..) | ExprKind::AddrOf(..)) {
            break;
        }
        at = parent;
    }
    let is_looped = cx
        .around(e)
        .skip(1)
        .take(2)
        .any(|p| cx.for_loop(p).is_some_and(|l| l.iter == e));
    if is_equal && !is_looped {
        return;
    }
    let mut finding = Finding::new(
        REVERSED_EMPTY_RANGES,
        cx.span(e),
        "this range is empty so it will yield no values",
    );
    if !is_equal {
        let dots = if range.closed { "..=" } else { ".." };
        let text = format!(
            "({}{dots}{}).rev()",
            cx.text_in(end, cx.span(e)),
            cx.text_in(start, cx.span(e))
        );
        let help = "consider using the following if you are attempting to iterate over this range in reverse";
        finding = finding.suggest(help, cx.span(e), text, Applicability::Maybe);
    }
    cx.lint(e, finding);
}

/// `v = v.into_iter().filter(…).collect()`
pub fn retain(cx: &BodyCx<'_>, e: ExprId, place: ExprId, value: ExprId) {
    if !cx.wants(MANUAL_RETAIN) || cx.span(e).from_expansion() {
        return;
    }
    let Some(collect) = cx.std_method(value, "Iterator::collect") else {
        return;
    };
    let mut filtered = collect.receiver;
    let mut is_cloned = false;
    if let Some(m) = cx.method(filtered).filter(|_| {
        matches!(
            cx.std_call(filtered),
            Some("Iterator::copied" | "Iterator::cloned" | "ToOwned::to_owned")
        )
    }) {
        filtered = m.receiver;
        is_cloned = m.name != "to_owned";
    }
    if matches!(cx.kind(value), ExprKind::MethodCall { segment, .. } if segment.args.is_some()) {
        return;
    }
    let Some(filter) = cx.std_method(filtered, "Iterator::filter") else {
        return;
    };
    if !cx
        .method(filter.receiver)
        .is_some_and(|all| all.args.is_empty() && cx.same(all.receiver, place))
    {
        return;
    }
    let ty = cx.ty(place);
    if ty != cx.ty(value) {
        return;
    }
    let (Some(name), Some(called)) = (cx.std_ty(ty), cx.std_call(filter.receiver)) else {
        return;
    };
    let method = called.rsplit("::").next().unwrap_or_default();
    let is_map = matches!(name, "HashMap" | "BTreeMap");
    let is_supported = match name {
        "Vec" | "VecDeque" => true,
        "HashMap" | "HashSet" => cx.msrv(1, 18),
        "String" => cx.msrv(1, 26),
        "BTreeMap" | "BTreeSet" => cx.msrv(1, 53),
        "BinaryHeap" => cx.msrv(1, 70),
        _ => false,
    };
    let is_whole = match method {
        "into_iter" => !is_cloned,
        "iter" => is_cloned && !is_map,
        "chars" => name == "String",
        _ => false,
    };
    let Some((pat, body)) = cx
        .closure1(filter.args[0])
        .filter(|_| is_supported && is_whole)
    else {
        return;
    };
    let text = cx.snippet(cx.pat_span(pat));
    let pat = match (method, cx.pat(pat)) {
        _ if is_map => match cx.pat(pat) {
            PatKind::Tuple { pats, .. } if pats.len() == 2 => {
                let part = |p: PatId, kind: &str| match cx.pat(p) {
                    PatKind::Wild => "_".to_owned(),
                    _ => format!("{kind}{}", cx.snippet(cx.pat_span(p))),
                };
                format!("{}, {}", part(pats[0], "&"), part(pats[1], "&mut "))
            }
            _ => return,
        },
        ("iter" | "chars", PatKind::Ref(..)) => text.strip_prefix('&').unwrap_or(text).to_owned(),
        ("iter", PatKind::Tuple { .. }) | ("into_iter", _) => text.to_owned(),
        _ => return,
    };
    let span = cx.span(e);
    let new = format!(
        "{}.retain(|{pat}| {})",
        cx.text_at(place, Prec::Postfix, span),
        cx.text_in(body, span)
    );
    let finding = Finding::new(
        MANUAL_RETAIN,
        span,
        "this expression can be written more simply using `.retain()`",
    );
    cx.lint(
        e,
        finding.suggest(
            "consider calling `.retain()` instead",
            span,
            new,
            Applicability::Maybe,
        ),
    );
}

pub fn call(cx: &BodyCx<'_>, e: ExprId, f: ExprId) {
    if cx.std_call(e) == Some("Default::default")
        && cx.is(cx.ty(e), "Empty")
        && let ExprKind::Path(QPath::TypeRelative(ty, _)) = cx.kind(f)
        && !cx.span(e).from_expansion()
    {
        let written = match &ty.kind {
            TyKind::Path(QPath::Resolved(_, path)) => path
                .segments
                .last()
                .and_then(|segment| segment.args.as_ref())
                .is_some(),
            _ => false,
        };
        let item = cx.item_ty(cx.ty(e)).filter(|_| written);
        let item = item.map(|_| {
            let text = cx.snippet(ty.span);
            text[text.find('<').unwrap_or(0)..].to_owned()
        });
        let path = format!("{}::iter::empty", cx.std());
        let text = format!(
            "{path}{}()",
            item.map_or(String::new(), |item| format!("::{item}"))
        );
        let message = format!("`{path}()` is the more idiomatic way");
        cx.replace(DEFAULT_INSTEAD_OF_ITER_EMPTY, e, &message, "try", text);
    }
}

/// `for i in 0_u8.. {}`
pub fn unbounded(cx: &BodyCx<'_>, e: ExprId) {
    let Some(l) = cx.for_loop(e) else { return };
    let Some(range) = cx.range(l.iter).filter(|range| range.end.is_none()) else {
        return;
    };
    let Some(start) = range.start.filter(|_| cx.wants(FOR_UNBOUNDED_RANGE)) else {
        return;
    };
    let ty = cx.ty(start);
    let is_small = matches!(
        ty.kind(),
        Kind::Uint(UintTy::U8 | UintTy::U16) | Kind::Int(IntTy::I8 | IntTy::I16) | Kind::Char
    );
    if !is_small || cx.can_leave(l.body) || cx.span(l.iter).from_expansion() {
        return;
    }
    let leaves = crate::tree::any_here(cx.body, l.body, &mut |e| {
        matches!(cx.kind(e), ExprKind::Break { .. } | ExprKind::Return(_)) || cx.ty(e).is_never()
    });
    if leaves {
        return;
    }
    let span = cx.span(l.iter);
    let end = span.with_lo(span.hi);
    let finding = Finding::new(FOR_UNBOUNDED_RANGE, span, "for loop on unbounded range");
    let help = "for loops over unbounded ranges will wrap around and may panic, consider adding an inclusive high bound";
    cx.lint(
        e,
        finding.suggest(help, end, format!("={}::MAX", ty), Applicability::Maybe),
    );
}
