//! Strings and characters. After clippy's `methods::{collapsible_str_replace, redundant_as_str,
//! string_from_utf8_as_bytes, sliced_string_as_bytes, unnecessary_as_slice,
//! needless_character_iteration, is_empty, manual_c_str_literals, str_splitn}`,
//! `manual_ignore_case_cmp`, `to_digit_is_some`, `manual_is_ascii_check`, `from_str_radix_10`,
//! `manual_strip`, `unnecessary_owned_empty_strings`, `byte_char_slices` and `strlen_on_c_strings`.

use super::methods::strings::macro_name;
use crate::cx::{BodyCx, Method, Prec};
use crate::diag::{Applicability, Finding};
use crate::lint::*;
use crate::tree::{Role, SpanExt};
use urc_hir::*;
use urc_resolve::macros::builtin::unescape_str;
use urc_syntax::token::LitKind;
use urc_ty::{Ty as Type, TyKind as Kind};

pub fn method(cx: &BodyCx<'_>, e: ExprId) {
    let (Some(name), Some(m)) = (cx.std_call(e), cx.method(e)) else {
        return;
    };
    let span = cx.span(e);
    match name {
        "str::replace" => replace(cx, e, m),
        "String::as_str" => {
            let Some(next) = cx
                .parent(e)
                .and_then(|next| cx.method(next))
                .filter(|next| next.receiver == e)
            else {
                return;
            };
            if matches!(next.name, "as_bytes" | "is_empty")
                && cx.is(cx.ty(m.receiver), "String")
                && !span.from_expansion()
            {
                let message = "this `as_str` is redundant and can be removed as the method immediately following exists on `String` too";
                let from = m.name_span.to(next.name_span);
                cx.lint(
                    e,
                    Finding::new(REDUNDANT_AS_STR, from, message).suggest(
                        "try",
                        from,
                        next.name,
                        Applicability::Exact,
                    ),
                );
            }
        }
        "Vec::as_slice" | "Vec::as_mut_slice" => as_slice(cx, e, m),
        "str::as_bytes" => {
            let ExprKind::Index(text, at, _) = cx.kind(m.receiver) else {
                return;
            };
            let ty = cx.peel_refs(cx.ty(*text));
            let Some(range) = cx
                .range(*at)
                .filter(|_| *ty.kind() == Kind::Str || cx.is(ty, "String"))
            else {
                return;
            };
            if span.from_expansion() || range.start.is_none() && range.end.is_none() {
                return;
            }
            let new = format!(
                "&{}.as_bytes()[{}]",
                cx.text_at(*text, Prec::Postfix, span),
                cx.text_in(*at, span)
            );
            cx.replace_maybe(
                SLICED_STRING_AS_BYTES,
                e,
                "calling `as_bytes` after slicing a string",
                "try",
                new,
            );
        }
        "Iterator::all" | "Iterator::any" => all_ascii(cx, e, m, name == "Iterator::all"),
        "Option::is_some" | "Option::is_none" => to_digit(cx, e, m, name == "Option::is_some"),
        "Range::contains" | "RangeInclusive::contains" => contains(cx, e, m),
        "str::is_empty" | "slice::is_empty" | "String::is_empty" | "Vec::is_empty" => {
            is_empty(cx, e, m)
        }
        "Iterator::nth" => nth(cx, e, m),
        "str::as_ptr" | "slice::as_ptr" => as_ptr(cx, e, m),
        _ => {}
    }
}

fn replace(cx: &BodyCx<'_>, e: ExprId, last: Method<'_>) {
    let same = |a, b| crate::same::Same::without_effects(cx).exprs(a, b);
    let is_char = |m: &Method<'_>| *cx.ty(m.args[0]).kind() == Kind::Char;
    let follows = cx.parent(e).filter(|&p| {
        cx.std_method(p, "str::replace")
            .is_some_and(|p| p.receiver == e && is_char(&p))
    });
    if !cx.wants(COLLAPSIBLE_STR_REPLACE)
        || !is_char(&last)
        || !cx.msrv(1, 58)
        || cx.span(e).from_expansion()
    {
        return;
    }
    if follows
        .and_then(|p| cx.method(p))
        .is_some_and(|p| same(p.args[1], last.args[1]))
    {
        return;
    }
    let (mut from, mut at, mut first) = (Vec::new(), e, last);
    while let Some(m) = cx.std_method(at, "str::replace") {
        if !is_char(&m) || !same(m.args[1], last.args[1]) {
            break;
        }
        from.push(cx.text_in(m.args[0], cx.span(e)));
        first = m;
        at = m.receiver;
    }
    if from.len() < 2 {
        return;
    }
    from.reverse();
    from.dedup();
    let span = cx.span(e).with_lo(first.name_span.lo);
    let what = if from.len() == 1 {
        from[0].to_owned()
    } else {
        format!("[{}]", from.join(", "))
    };
    let text = format!("replace({what}, {})", cx.text_in(last.args[1], cx.span(e)));
    let finding = Finding::new(
        COLLAPSIBLE_STR_REPLACE,
        span,
        "used consecutive `str::replace` call",
    );
    cx.lint(
        e,
        finding.suggest("replace with", span, text, Applicability::Exact),
    );
}

fn as_slice(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    let Some(parent) = cx.parent(e).filter(|_| !cx.span(e).from_expansion()) else {
        return;
    };
    let Some(next) = cx.method(parent).filter(|next| next.receiver == e) else {
        return;
    };
    let in_trait = cx
        .callee(parent)
        .and_then(|def| cx.hir.parent(def))
        .is_some_and(|of| cx.hir.def_kind(of) == DefKind::Trait);
    if in_trait
        || matches!(next.name, "as_ptr" | "as_mut_ptr")
        || !cx.is(cx.peel_refs(cx.ty(m.receiver)), "Vec")
    {
        return;
    }
    let name = m.name;
    let message = format!(
        "this `{name}` is unnecessary because the following method (`{}`) can be called on `Vec` directly",
        next.name
    );
    let span = cx.span(e).with_lo(cx.span(m.receiver).hi);
    cx.lint(
        e,
        Finding::new(UNNECESSARY_AS_SLICE, span, message).suggest(
            format!("remove `{name}`"),
            span,
            "",
            Applicability::Exact,
        ),
    );
}

/// `s.chars().all(|c| c.is_ascii())`
fn all_ascii(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>, is_all: bool) {
    let Some(chars) = cx.std_method(m.receiver, "str::chars") else {
        return;
    };
    let Some((pat, body)) = cx.closure1(m.args[0]) else {
        return;
    };
    let mut body = cx.peel_blocks(body);
    let mut is_negated = false;
    if let ExprKind::Unary(UnOp::Not, inner) = cx.kind(body) {
        (body, is_negated) = (cx.peel_blocks(*inner), true);
    }
    let c = match (cx.kind(body), cx.std_call(body)) {
        (ExprKind::MethodCall { receiver, .. }, Some("char::is_ascii")) => *receiver,
        (ExprKind::Call(_, args), Some("char::is_ascii")) => cx.peel_refs_of(args[0]),
        _ => return,
    };
    if cx.local(c).is_none() || cx.local(c) != cx.pat_local(pat) || is_all == is_negated {
        return;
    }
    let receiver = cx.text_at(chars.receiver, Prec::Postfix, cx.span(e));
    let text = format!("{}{receiver}.is_ascii()", if is_all { "" } else { "!" });
    cx.replace(
        NEEDLESS_CHARACTER_ITERATION,
        e,
        "checking if a string is ascii using iterators",
        "try",
        text,
    );
}

/// `c.to_digit(8).is_some()`
fn to_digit(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>, is_some: bool) {
    if cx.std_call(m.receiver) != Some("char::to_digit") || cx.in_const(e) && !cx.msrv(1, 87) {
        return;
    }
    let span = cx.span(e);
    let not = if is_some { "" } else { "!" };
    let text = match cx.kind(m.receiver) {
        ExprKind::MethodCall { receiver, args, .. } => {
            format!(
                "{not}{}.is_digit({})",
                cx.text_at(*receiver, Prec::Postfix, span),
                cx.text_in(args[0], span)
            )
        }
        ExprKind::Call(_, args) => format!(
            "{not}char::is_digit({}, {})",
            cx.text_in(args[0], span),
            cx.text_in(args[1], span)
        ),
        _ => return,
    };
    let call = if is_some { "is_some" } else { "is_none" };
    cx.replace(
        TO_DIGIT_IS_SOME,
        e,
        &format!("use of `.to_digit(..).{call}()`"),
        "try",
        text,
    );
}

/// `a.to_ascii_lowercase() == b.to_ascii_lowercase()`
pub fn compared(cx: &BodyCx<'_>, e: ExprId, op: BinOpKind, a: ExprId, b: ExprId) {
    if !matches!(op, BinOpKind::Eq | BinOpKind::Ne) || !cx.wants(MANUAL_IGNORE_CASE_CMP) {
        return;
    }
    #[derive(PartialEq)]
    enum Side {
        Lower,
        Upper,
        Literal,
    }
    let owns = |ty: Type| {
        matches!(ty.kind(), Kind::Char | Kind::Uint(_)) || cx.is(ty, "Vec") || cx.is(ty, "String")
    };
    let side = |e: ExprId| match cx.kind(e) {
        ExprKind::Lit(_) => Some((e, Side::Literal)),
        ExprKind::MethodCall {
            receiver, segment, ..
        } => {
            let side = match segment.ident.as_str() {
                "to_ascii_lowercase" => Side::Lower,
                "to_ascii_uppercase" => Side::Upper,
                _ => return None,
            };
            let ty = cx.peel_refs(cx.ty(*receiver));
            let is_known = owns(ty)
                || matches!(ty.kind(), Kind::Str | Kind::Slice(_))
                || cx.is(ty, "OsStr")
                || cx.is(ty, "OsString");
            (is_known && cx.callee(e).and_then(|def| cx.std_name(def)).is_some())
                .then_some((*receiver, side))
        }
        _ => None,
    };
    let (Some((left, l)), Some((right, r))) = (side(a), side(b)) else {
        return;
    };
    if (l == Side::Literal || r == Side::Literal) == (l == r) {
        return;
    }
    let borrowed = match r {
        Side::Literal => matches!(
            cx.lit(right).map(|lit| lit.kind),
            Some(LitKind::Char | LitKind::Byte)
        ),
        _ => owns(cx.ty(right)),
    };
    let span = cx.span(e);
    let not = if op == BinOpKind::Ne { "!" } else { "" };
    let borrow = if borrowed { "&" } else { "" };
    let text = format!(
        "{not}{}.eq_ignore_ascii_case({borrow}{})",
        cx.text_at(left, Prec::Postfix, span),
        cx.text_at(
            right,
            if borrowed { Prec::Prefix } else { Prec::Jump },
            span
        )
    );
    let help = "consider using `.eq_ignore_ascii_case()` instead";
    cx.replace(
        MANUAL_IGNORE_CASE_CMP,
        e,
        "manual case-insensitive ASCII comparison",
        help,
        text,
    );
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Chars {
    Upper,
    Lower,
    Digit,
    HexUpper,
    HexLower,
}

fn chars(cx: &BodyCx<'_>, start: Option<ExprId>, end: Option<ExprId>) -> Option<Chars> {
    let text = |e: Option<ExprId>| {
        let e = cx.peel_refs_of(e?);
        let lit = cx.lit(e)?;
        matches!(lit.kind, LitKind::Char | LitKind::Byte).then(|| lit.symbol.as_str())
    };
    Some(match (text(start)?, text(end)?) {
        ("A", "Z") => Chars::Upper,
        ("a", "z") => Chars::Lower,
        ("0", "9") => Chars::Digit,
        ("A", "F") => Chars::HexUpper,
        ("a", "f") => Chars::HexLower,
        _ => return None,
    })
}

/// The method that says whether a character is one of these.
fn check_of(cx: &BodyCx<'_>, mut ranges: Vec<Chars>) -> Option<&'static str> {
    ranges.sort_unstable();
    Some(match ranges.as_slice() {
        [Chars::Upper] => "is_ascii_uppercase",
        [Chars::Lower] => "is_ascii_lowercase",
        [Chars::Digit] => "is_ascii_digit",
        [Chars::Upper, Chars::Lower] => "is_ascii_alphabetic",
        [Chars::Upper, Chars::Lower, Chars::Digit] => "is_ascii_alphanumeric",
        [Chars::Digit, Chars::HexUpper, Chars::HexLower] => "is_ascii_hexdigit",
        _ => return None,
    })
    .filter(|_| cx.msrv(1, 24))
}

fn is_checkable(ty: Type) -> bool {
    matches!(ty.kind(), Kind::Char | Kind::Uint(UintTy::U8))
}

fn ascii(cx: &BodyCx<'_>, e: ExprId, span: urc_span::Span, value: ExprId, check: &str) {
    if cx.in_const(e) && !cx.msrv(1, 47) {
        return;
    }
    let value = cx.peel_refs_of(value);
    let text = format!("{}.{check}()", cx.text_at(value, Prec::Postfix, span));
    let finding = Finding::new(
        MANUAL_IS_ASCII_CHECK,
        span,
        "manual check for common ascii range",
    );
    // A parameter without a type can have it from the range.
    let is_certain = cx
        .local(value)
        .is_none_or(|local| cx.is_local_certain(local));
    let applicability = if is_certain {
        Applicability::Exact
    } else {
        Applicability::Maybe
    };
    cx.lint(e, finding.suggest("try", span, text, applicability));
}

/// `('a'..='z').contains(&c)`
fn contains(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    let Some(range) = cx
        .range(m.receiver)
        .filter(|range| range.closed && !cx.span(e).from_expansion())
    else {
        return;
    };
    let value = m.args[0];
    if !cx.wants(MANUAL_IS_ASCII_CHECK) || !is_checkable(cx.peel_refs(cx.ty(value))) {
        return;
    }
    let Some(check) = chars(cx, range.start, range.end).and_then(|found| check_of(cx, vec![found]))
    else {
        return;
    };
    ascii(cx, e, cx.span(e), value, check);
}

/// `matches!(c, 'a'..='z' | 'A'..='Z')`
pub fn matched(cx: &BodyCx<'_>, e: ExprId, scrutinee: ExprId, arms: &[Arm]) {
    if macro_name(cx, e) != Some("matches") || !cx.wants(MANUAL_IS_ASCII_CHECK) {
        return;
    }
    let Some(arm) = arms.first().filter(|arm| arm.guard.is_none()) else {
        return;
    };
    if !is_checkable(cx.peel_refs(cx.ty(scrutinee))) {
        return;
    }
    fn ranges(cx: &BodyCx<'_>, pat: PatId, out: &mut Vec<Chars>) -> bool {
        match cx.pat(pat) {
            PatKind::Or(pats) => pats.iter().all(|&pat| ranges(cx, pat, out)),
            PatKind::Range { lo, hi, end } if *end != RangeEnd::Excluded => {
                match chars(cx, *lo, *hi) {
                    Some(found) => {
                        out.push(found);
                        true
                    }
                    None => false,
                }
            }
            _ => false,
        }
    }
    let mut found = Vec::new();
    if ranges(cx, arm.pat, &mut found)
        && let Some(check) = check_of(cx, found)
    {
        let call = cx.span(e).ctxt.outer_expn().data().call_site;
        if !call.from_expansion() {
            ascii(cx, e, call, scrutinee, check);
        }
    }
}

/// Whether what an expression gives is empty, if that's certain.
fn emptiness(cx: &BodyCx<'_>, e: ExprId) -> Option<bool> {
    let init = cx.peel_refs_of(cx.initializer(e));
    if init != cx.peel_refs_of(e) {
        // What an attribute goes for may not always be there.
        let span = cx.stmt_of(init)?;
        let start = span.lo.saturating_sub(200);
        let before = cx.snippet(span.with_lo(start).with_hi(span.lo));
        if before.trim_end().ends_with(']')
            || cx.snippet(span).starts_with('#')
            || cx.span(init).from_expansion()
            || !cx.snippet(cx.span(init)).starts_with(['"', 'b', 'r', '['])
        {
            return None;
        }
    }
    match cx.kind(init) {
        ExprKind::Lit(lit)
            if matches!(
                lit.kind,
                LitKind::Str | LitKind::StrRaw(_) | LitKind::ByteStr | LitKind::ByteStrRaw(_)
            ) =>
        {
            Some(lit.symbol.as_str().is_empty())
        }
        ExprKind::Array(items) => Some(items.is_empty()),
        _ => None,
    }
}

fn is_empty(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    if !cx.wants(CONST_IS_EMPTY) || cx.span(e).ctxt != cx.span(m.receiver).ctxt || cx.in_const(e) {
        return;
    }
    if let Some(is_empty) = emptiness(cx, m.receiver) {
        let message = format!("this expression always evaluates to {is_empty}");
        cx.lint(e, Finding::new(CONST_IS_EMPTY, cx.span(e), message));
    }
}

/// `s.splitn(2, '=').nth(1)?`
fn nth(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    let Some(split) = cx.method(m.receiver) else {
        return;
    };
    let name = match cx.std_call(m.receiver) {
        Some("str::splitn") => "split_once",
        Some("str::rsplitn") => "rsplit_once",
        _ => return,
    };
    if !cx.wants(MANUAL_SPLIT_ONCE)
        || !cx.msrv(1, 52)
        || !cx.is_lit(split.args[0], 2)
        || cx.span(e).from_expansion()
    {
        return;
    }
    let pattern = cx.peel_refs(cx.ty(split.args[1]));
    if !matches!(pattern.kind(), Kind::Char | Kind::Str) {
        return;
    }
    let Some(at) = cx.int_lit(m.args[0]) else {
        return;
    };
    let part = match (at, name) {
        (0, "rsplit_once") | (1, "split_once") => 1,
        (1, "rsplit_once") => 0,
        _ => return,
    };
    let Some(outer) = cx.real_parent(e) else {
        return;
    };
    let after = match cx.std_call(outer) {
        Some("Option::unwrap") => ".unwrap()",
        _ if cx.tried(outer) == Some(e) => "?",
        _ => return,
    };
    let span = cx.span(outer);
    let message = format!("manual implementation of `{name}`");
    let receiver = cx.text_at(split.receiver, Prec::Postfix, span);
    let text = format!(
        "{receiver}.{name}({}){after}.{part}",
        cx.text_in(split.args[1], span)
    );
    let finding = Finding::new(MANUAL_SPLIT_ONCE, span, message);
    cx.lint(e, finding.suggest("try", span, text, Applicability::Exact));
}

pub fn call(cx: &BodyCx<'_>, e: ExprId, args: &[ExprId]) {
    match (cx.std_call(e), args) {
        (Some("str::from_utf8" | "converts::from_utf8"), &[bytes]) => {
            let ExprKind::AddrOf(_, _, sliced) = cx.kind(bytes) else {
                return;
            };
            let ExprKind::Index(all, range, _) = cx.kind(*sliced) else {
                return;
            };
            let Some(m) = cx
                .std_method(*all, "str::as_bytes")
                .filter(|_| cx.range(*range).is_some())
            else {
                return;
            };
            let text = format!(
                "Some(&{}[{}])",
                cx.text_at(m.receiver, Prec::Postfix, cx.span(e)),
                cx.text_in(*range, cx.span(e))
            );
            let message =
                "calling a slice of `as_bytes()` with `from_utf8` should be not necessary";
            cx.replace_maybe(STRING_FROM_UTF8_AS_BYTES, e, message, "try", text);
        }
        (Some(name), &[text, radix]) if name.ends_with("::from_str_radix") => {
            let ty = cx.peel_refs(cx.ty(text));
            let ExprKind::Call(f, _) = cx.kind(e) else {
                return;
            };
            let ExprKind::Path(QPath::TypeRelative(of, _)) = cx.kind(*f) else {
                return;
            };
            let of = cx.tcx_ty(of);
            if !cx.is_lit(radix, 10)
                || !matches!(of.kind(), Kind::Int(_) | Kind::Uint(_))
                || cx.in_const(e)
                || cx.span(e).from_expansion()
            {
                return;
            }
            // `&text` of what holds a string isn't needed.
            let text = match cx.kind(text) {
                ExprKind::AddrOf(_, _, inner)
                    if cx.is(cx.ty(*inner), "String")
                        || matches!(cx.ty(*inner).kind(), Kind::Str) =>
                {
                    *inner
                }
                _ => text,
            };
            if !matches!(ty.kind(), Kind::Str) && !cx.is(ty, "String") {
                return;
            }
            let text = format!(
                "{}.parse::<{of}>()",
                cx.text_at(text, Prec::Postfix, cx.span(e))
            );
            let message =
                "this call to `from_str_radix` can be replaced with a call to `str::parse`";
            cx.replace_maybe(FROM_STR_RADIX_10, e, message, "try", text);
        }
        (
            Some(
                "CStr::from_ptr"
                | "CStr::from_bytes_with_nul"
                | "CStr::from_bytes_with_nul_unchecked",
            ),
            &[bytes],
        ) => c_str(cx, e, bytes),
        _ => {}
    }
    strlen(cx, e, args);
}

fn strlen(cx: &BodyCx<'_>, e: ExprId, args: &[ExprId]) {
    let &[pointer] = args else { return };
    let is_strlen = cx.callee(e).is_some_and(|def| {
        cx.hir.name(def).as_str() == "strlen" && matches!(cx.hir.get_item(def).map(|item| &item.kind), Some(ItemKind::Fn(f)) if f.body.is_none())
    });
    if !is_strlen || !cx.wants(STRLEN_ON_C_STRINGS) || cx.span(e).from_expansion() {
        return;
    }
    let Some(m) = cx.method(pointer).filter(|m| m.name == "as_ptr") else {
        return;
    };
    let ty = cx.peel_refs(cx.ty(m.receiver));
    let (kind, is_c) = match cx.std_ty(ty) {
        Some("CStr") => ("`CStr` value", true),
        Some("CString") => ("`CString` value", true),
        _ => match cx.std_call(pointer) {
            Some("CStr::as_ptr") => ("type that dereferences to `CStr`", true),
            _ => ("", false),
        },
    };
    if !is_c {
        return;
    }
    let method = if cx.msrv(1, 79) {
        "count_bytes()"
    } else {
        "to_bytes().len()"
    };
    let block = cx.parent(e).filter(|&p| matches!(cx.kind(p), ExprKind::Block(block, _) if block.stmts.is_empty() && block.tail == Some(e)));
    let whole = block
        .filter(|&p| cx.text(p).starts_with("unsafe"))
        .unwrap_or(e);
    let span = cx.span(whole);
    let text = format!("{}.{method}", cx.text_at(m.receiver, Prec::Postfix, span));
    let finding = Finding::new(
        STRLEN_ON_C_STRINGS,
        span,
        format!("using `libc::strlen` on a {kind}"),
    );
    cx.lint(e, finding.suggest("use", span, text, Applicability::Exact));
}

/// A byte string that ends in the only NUL it has, as a C string literal.
fn as_c_literal(cx: &BodyCx<'_>, e: ExprId) -> Option<String> {
    let lit = cx.lit(e)?;
    if cx.span(e).from_expansion()
        || !cx.msrv(1, 77)
        || cx.hir.edition_of(cx.def) < urc_span::Edition::E2021
    {
        return None;
    }
    let text = match lit.kind {
        LitKind::Str => cx.text(e),
        LitKind::ByteStr => cx.text(e).strip_prefix('b')?,
        _ => return None,
    };
    let inside = text.strip_prefix('"')?.strip_suffix('"')?;
    let inside = inside
        .strip_suffix("\\0")
        .or_else(|| inside.strip_suffix("\\x00"))?;
    (!inside.contains("\\0") && !inside.contains("\\x00") && !inside.ends_with('\\'))
        .then(|| format!("c\"{inside}\""))
}

fn c_str(cx: &BodyCx<'_>, e: ExprId, bytes: ExprId) {
    if !cx.wants(MANUAL_C_STR_LITERALS) {
        return;
    }
    let is_pointer = cx.std_call(e) == Some("CStr::from_ptr");
    let mut literal = bytes;
    while let Some(m) = cx
        .method(literal)
        .filter(|m| is_pointer && matches!(m.name, "cast" | "as_ptr"))
    {
        literal = m.receiver;
    }
    while let ExprKind::Cast(inner, _) = cx.kind(literal) {
        literal = *inner;
        while let Some(m) = cx
            .method(literal)
            .filter(|m| matches!(m.name, "cast" | "as_ptr"))
        {
            literal = m.receiver;
        }
    }
    let Some(text) = as_c_literal(cx, literal) else {
        return;
    };
    let (message, whole) = match is_pointer {
        true => ("calling `CStr::from_ptr` with a byte string literal", e),
        false => {
            let unwrapped = cx
                .parent(e)
                .filter(|&p| matches!(cx.std_call(p), Some("Result::unwrap" | "Result::expect")));
            (
                "calling `CStr::new` with a byte string literal",
                unwrapped.unwrap_or(e),
            )
        }
    };
    // What can fail is another type than the literal.
    if whole == e && cx.std_call(e) == Some("CStr::from_bytes_with_nul") {
        return;
    }
    cx.replace(
        MANUAL_C_STR_LITERALS,
        whole,
        message,
        "use a `c\"\"` literal",
        text,
    );
}

/// `"foo\0".as_ptr()`
fn as_ptr(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    if !cx.wants(MANUAL_C_STR_LITERALS) {
        return;
    }
    let Some(text) = as_c_literal(cx, m.receiver) else {
        return;
    };
    let is_cast = cx.parent(e).filter(|&p| {
        matches!(cx.kind(p), ExprKind::Cast(..)) || cx.method(p).is_some_and(|m| m.name == "cast")
    });
    let Some(whole) = is_cast else { return };
    if cx
        .around(e)
        .skip(1)
        .take(3)
        .any(|p| cx.std_call(p) == Some("CStr::from_ptr"))
        || !is_byte(cx.ty(whole))
    {
        return;
    }
    let finding = Finding::new(
        MANUAL_C_STR_LITERALS,
        cx.span(m.receiver),
        "manually constructing a nul-terminated string",
    );
    let finding = finding.suggest(
        "use a `c\"\"` literal",
        cx.span(m.receiver),
        text,
        Applicability::Maybe,
    );
    cx.lint(
        e,
        finding.note("the type of `c\"\".as_ptr()` can differ and is platform dependent"),
    );
}

/// `*const i8` and `*const u8`
fn is_byte(ty: Type) -> bool {
    matches!(ty.kind(), Kind::RawPtr(to, _) if matches!(to.kind(), Kind::Int(IntTy::I8) | Kind::Uint(UintTy::U8)))
}

/// `&String::new()`, `&[b'a', b'b']`
pub fn borrow(cx: &BodyCx<'_>, e: ExprId, mutability: Mutability, place: ExprId) {
    if mutability == Mutability::Mut || cx.span(e).from_expansion() {
        return;
    }
    if let ExprKind::Array(items) = cx.kind(place)
        && items.len() > 1
        && cx.wants(BYTE_CHAR_SLICES)
    {
        let text = |&item: &ExprId| {
            let lit = cx
                .lit(item)
                .filter(|lit| lit.kind == LitKind::Byte && !cx.span(item).from_expansion())?;
            Some(match lit.symbol.as_str() {
                "\"" => "\\\"",
                "\\'" => "'",
                text => text,
            })
        };
        if let Some(text) = items.iter().map(text).collect::<Option<String>>() {
            cx.replace(
                BYTE_CHAR_SLICES,
                e,
                "can be more succinctly written as a byte str",
                "try",
                format!("b\"{text}\""),
            );
        }
        return;
    }
    if !matches!(cx.ty_adjusted(e).kind(), Kind::Ref(to, _) if *to.kind() == Kind::Str)
        || !cx.is(cx.ty(place), "String")
    {
        return;
    }
    let message = match (cx.std_call(place), cx.kind(place)) {
        (Some("String::new"), _) => {
            "usage of `&String::new()` for a function expecting a `&str` argument"
        }
        (Some("From::from"), ExprKind::Call(_, args))
            if cx
                .lit(args[0])
                .is_some_and(|lit| lit.kind == LitKind::Str && lit.symbol.as_str().is_empty()) =>
        {
            "usage of `&String::from(\"\")` for a function expecting a `&str` argument"
        }
        _ => return,
    };
    if matches!(cx.role(e), Role::Arg(_)) {
        cx.replace(
            UNNECESSARY_OWNED_EMPTY_STRINGS,
            e,
            message,
            "try",
            "\"\"".to_owned(),
        );
    }
}

/// `if s.starts_with("ab") { &s[2..] }`
pub fn strip(cx: &BodyCx<'_>, e: ExprId, cond: ExprId, then: ExprId) {
    if !cx.wants(MANUAL_STRIP) || !cx.msrv(1, 45) || cx.span(e).from_expansion() {
        return;
    }
    let Some(tested) = cx.method(cond) else {
        return;
    };
    let (kind, is_prefix) = match cx.std_call(cond) {
        Some("str::starts_with") => ("prefix", true),
        Some("str::ends_with") => ("suffix", false),
        _ => return,
    };
    let Some(target) = cx.path_res(tested.receiver) else {
        return;
    };
    let pattern = tested.args[0];
    let count = |e: ExprId| {
        cx.constant(e).and_then(|value| match value {
            crate::consts::Value::Int(value) => u128::try_from(value).ok(),
            _ => None,
        })
    };
    let literal = cx.lit(pattern).and_then(|lit| match lit.kind {
        LitKind::Str => unescape_str(lit.symbol.as_str(), false).map(|text| text.len() as u128),
        LitKind::StrRaw(_) => Some(lit.symbol.as_str().len() as u128),
        LitKind::Char => urc_ty::consteval::parse_char_lit(lit.symbol.as_str())
            .and_then(char::from_u32)
            .map(|c| c.len_utf8() as u128),
        _ => None,
    });
    let is_target = |e: ExprId| cx.path_res(e) == Some(target);
    let len_of = |e: ExprId| {
        cx.method(e)
            .filter(|m| m.name == "len" && m.args.is_empty())
            .map(|m| m.receiver)
    };
    let is_length = |e: ExprId| match literal {
        Some(length) if count(e).is_some() => count(e) == Some(length),
        _ => len_of(e).is_some_and(|of| cx.same(of, pattern)),
    };
    let mut found = Vec::new();
    crate::tree::any(cx.body, then, &mut |e| {
        if let ExprKind::Index(base, at, _) = cx.kind(e)
            && is_target(*base)
            && let Some(range) = cx.range(*at)
        {
            let strips = match (is_prefix, range.start, range.end) {
                (true, Some(start), None) => is_length(start),
                (false, None, Some(end)) if !range.closed => match cx.kind(end) {
                    ExprKind::Binary(BinOpKind::Sub, all, length) => {
                        len_of(*all).is_some_and(is_target) && is_length(*length)
                    }
                    _ => false,
                },
                _ => false,
            };
            if strips {
                found.push(e);
            }
        }
        false
    });
    let Some(&first) = found.first() else { return };
    if let Some(local) = cx.local(tested.receiver)
        && cx.uses_mutably(then, local)
    {
        return;
    }
    let finding = Finding::new(
        MANUAL_STRIP,
        cx.span(first),
        format!("stripping a {kind} manually"),
    );
    let finding = finding.note_at(cx.span(cond), format!("the {kind} was tested here"));
    let help = format!("try using the `strip_{kind}` method");
    let mut edits = vec![(
        cx.span(cond),
        format!(
            "let Some(<stripped>) = {}.strip_{kind}({}) ",
            cx.text_at(tested.receiver, Prec::Postfix, cx.span(e)),
            cx.text_in(pattern, cx.span(e))
        ),
    )];
    edits.extend(found.iter().map(|&e| {
        let outer = cx
            .parent(e)
            .filter(|&p| matches!(cx.kind(p), ExprKind::AddrOf(..)))
            .unwrap_or(e);
        (cx.span(outer), "<stripped>".to_owned())
    }));
    cx.lint(
        e,
        finding.suggest_all(help, edits, Applicability::Placeholders),
    );
}
