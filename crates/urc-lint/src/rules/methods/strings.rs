//! Calls on strings, characters and bytes.

use crate::cx::{BodyCx, Method, Prec};
use crate::diag::{Applicability, Finding};
use crate::lint::*;
use crate::tree::Role;
use urc_hir::*;
use urc_syntax::token::LitKind;
use urc_ty::{Ty as Type, TyKind as Kind};

pub fn check(cx: &BodyCx<'_>, e: ExprId, name: &str, m: Method<'_>) {
    if cx.span(m.receiver).ctxt != cx.span(e).ctxt {
        return;
    }
    match name {
        "String::push_str" => {
            if let Some(c) = one_char(cx, m.args[0]) {
                let base = cx.text_at(m.receiver, Prec::Postfix, cx.span(e));
                let message = "calling `push_str()` using a single-character string literal";
                let help = "consider using `push` with a character literal";
                cx.replace(
                    SINGLE_CHAR_ADD_STR,
                    e,
                    message,
                    help,
                    format!("{base}.push({c})"),
                );
            }
            format_push(cx, e, m.args[0]);
        }
        "String::insert_str" => {
            if let Some(c) = one_char(cx, m.args[1]) {
                let base = cx.text_at(m.receiver, Prec::Postfix, cx.span(e));
                let at = cx.text_in(m.args[0], cx.span(e));
                let message = "calling `insert_str()` using a single-character string literal";
                let help = "consider using `insert` with a character literal";
                cx.replace(
                    SINGLE_CHAR_ADD_STR,
                    e,
                    message,
                    help,
                    format!("{base}.insert({at}, {c})"),
                );
            }
        }
        "str::repeat" | "slice::repeat" => repeat_once(cx, e, m),
        "Iterator::collect" => str_repeat(cx, e, m),
        "str::splitn" | "str::rsplitn" => splitn(cx, e, m),
        "str::len" | "str::is_empty" | "slice::len" | "slice::is_empty" => needless_bytes(cx, e, m),
        "str::split_whitespace" => {
            if let Some(trim) = cx.method(m.receiver)
                && let Some("str::trim" | "str::trim_start" | "str::trim_end") =
                    cx.std_call(m.receiver)
            {
                let span = trim.name_span.to(m.name_span.shrink_to_lo());
                let message = format!(
                    "found call to `str::{}` before `str::split_whitespace`",
                    trim.name
                );
                let finding = Finding::new(TRIM_SPLIT_WHITESPACE, span, message);
                let help = format!("remove `{}()`", trim.name);
                cx.lint(e, finding.suggest(help, span, "", Applicability::Exact));
            }
        }
        "str::split" => split_newline(cx, e, m),
        "str::replace" => {
            let (from, to) = (string_lit(cx, m.args[0]), string_lit(cx, m.args[1]));
            if from.is_some() && from == to
                || cx.same(m.args[0], m.args[1]) && cx.is_pure(m.args[0])
            {
                let message = "replacing text with itself";
                cx.lint(e, Finding::new(NO_EFFECT_REPLACE, cx.span(e), message));
            }
        }
        "char::is_digit" => {
            let (instead, message) = match cx.int_lit(m.args[0]) {
                Some(10) => (
                    "is_ascii_digit",
                    "use of `char::is_digit` with literal radix of 10",
                ),
                Some(16) => (
                    "is_ascii_hexdigit",
                    "use of `char::is_digit` with literal radix of 16",
                ),
                _ => return,
            };
            if cx.msrv(1, 24) {
                let base = cx.text_at(m.receiver, Prec::Postfix, cx.span(e));
                cx.replace(
                    IS_DIGIT_ASCII_RADIX,
                    e,
                    message,
                    "try",
                    format!("{base}.{instead}()"),
                );
            }
        }
        "str::ends_with" => {
            let is_cased = |text: &str| {
                let extension = text.strip_prefix('.')?;
                let is_extension = (1..=5).contains(&extension.len())
                    && extension.chars().all(|c| c.is_ascii_alphanumeric())
                    && (extension.chars().all(|c| !c.is_ascii_uppercase())
                        || extension.chars().all(|c| !c.is_ascii_lowercase()))
                    && extension.chars().any(|c| c.is_ascii_alphabetic());
                is_extension.then_some(())
            };
            if string_lit(cx, m.args[0])
                .as_deref()
                .and_then(is_cased)
                .is_some()
                && !cx
                    .std_call(m.receiver)
                    .is_some_and(|name| name.contains("to_") && name.contains("case"))
            {
                let message = "case-sensitive file extension comparison";
                let span = cx.span(e);
                let finding =
                    Finding::new(CASE_SENSITIVE_FILE_EXTENSION_COMPARISONS, span, message);
                cx.lint(
                    e,
                    finding.help("consider using a case-insensitive comparison instead"),
                );
            }
        }
        _ => {}
    }
    str_chars_any(cx, e, name, m);
    char_pattern(cx, e, name, m);
}

/// The text of a string literal, without its escapes resolved.
pub fn string_lit(cx: &BodyCx<'_>, e: ExprId) -> Option<String> {
    let lit = cx.lit(e)?;
    matches!(lit.kind, LitKind::Str | LitKind::StrRaw(_)).then(|| lit.symbol.as_str().to_owned())
}

/// The character literal that's the same as a string literal of one character.
fn one_char(cx: &BodyCx<'_>, e: ExprId) -> Option<String> {
    let lit = cx.lit(e)?;
    if cx.span(e).from_expansion() {
        return None;
    }
    let text = lit.symbol.as_str();
    let is_raw = match lit.kind {
        LitKind::Str => false,
        LitKind::StrRaw(_) => true,
        _ => return None,
    };
    let escaped = match text {
        "'" => "\\'".to_owned(),
        "\\\"" if !is_raw => "\"".to_owned(),
        "\\" if is_raw => "\\\\".to_owned(),
        // A `char` that isn't ASCII would be encoded each time.
        _ if text.chars().count() == 1 && text.is_ascii() => text.to_owned(),
        _ if is_raw || !text.starts_with('\\') => return None,
        _ if text.len() == 2 => text.to_owned(),
        _ if text.starts_with("\\x") && text.len() == 4 => text.to_owned(),
        _ if text.starts_with("\\u{") && text.find('}') == Some(text.len() - 1) => text.to_owned(),
        _ => return None,
    };
    Some(format!("'{escaped}'"))
}

/// `s.push_str(&format!(…))`
fn format_push(cx: &BodyCx<'_>, e: ExprId, arg: ExprId) {
    if !cx.wants(FORMAT_PUSH_STRING) || cx.hir.no_std {
        return;
    }
    let made = cx.peel_refs_of(arg);
    if is_format(cx, made) {
        let finding = Finding::new(
            FORMAT_PUSH_STRING,
            cx.span(e),
            "`format!(..)` appended to existing `String`",
        );
        cx.lint(
            e,
            finding.help("consider using `write!` to avoid the extra allocation"),
        );
    }
}

/// Whether it's a call of `format!`.
pub fn is_format(cx: &BodyCx<'_>, e: ExprId) -> bool {
    macro_name(cx, e) == Some("format")
}

/// The macro of the standard library that a whole expression comes from.
pub fn macro_name(cx: &BodyCx<'_>, e: ExprId) -> Option<&'static str> {
    let span = cx.span(e);
    if !span.from_expansion() {
        return None;
    }
    let expn = span.ctxt.outer_expn().data();
    (cx.inputs.std_names.is_std_crate(expn.def_crate)).then(|| expn.name.as_str())
}

fn repeat_once(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    if !cx.is_lit(m.args[0], 1) {
        return;
    }
    let ty = cx.peel_refs(cx.ty_adjusted(m.receiver));
    let base = cx.text_at(m.receiver, Prec::Postfix, cx.span(e));
    let (what, instead, help) = match ty.kind() {
        Kind::Str if cx.is(cx.peel_refs(cx.ty(m.receiver)), "String") => (
            "a string literal",
            "clone",
            "consider using `.clone()` instead",
        ),
        Kind::Str => ("str", "to_string", "consider using `.to_string()` instead"),
        Kind::Slice(_) => ("slice", "to_vec", "consider using `.to_vec()` instead"),
        _ => return,
    };
    cx.replace(
        REPEAT_ONCE,
        e,
        &format!("calling `repeat(1)` on {what}"),
        help,
        format!("{base}.{instead}()"),
    );
}

/// `repeat('x').take(n).collect::<String>()`
fn str_repeat(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    if !cx.wants(MANUAL_STR_REPEAT) || !cx.msrv(1, 16) || !cx.is(cx.ty(e), "String") {
        return;
    }
    let Some(take) = cx.std_method(m.receiver, "Iterator::take") else {
        return;
    };
    let ExprKind::Call(_, args) = cx.kind(take.receiver) else {
        return;
    };
    if cx.std_call(take.receiver) != Some("repeat::repeat") || cx.span(args[0]).from_expansion() {
        return;
    }
    let ty = cx.ty(args[0]);
    let span = cx.span(e);
    let text = match cx.lit(args[0]) {
        Some(lit) if lit.kind == LitKind::Char => match lit.symbol.as_str() {
            "\\'" => "\"'\"".to_owned(),
            "\"" => "\"\\\"\"".to_owned(),
            text => format!("\"{text}\""),
        },
        _ if matches!(ty.kind(), Kind::Ref(ty, _) if *ty == Type::STR) || cx.is(ty, "String") => {
            cx.text_at(args[0], Prec::Postfix, span)
        }
        _ => return,
    };
    let n = cx.text_in(take.args[0], span);
    let message = "manual implementation of `str::repeat` using iterators";
    cx.replace(
        MANUAL_STR_REPEAT,
        e,
        message,
        "try",
        format!("{text}.repeat({n})"),
    );
}

fn splitn(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    let Some(n) = cx.int_lit(m.args[0]) else {
        return;
    };
    let is_empty = string_lit(cx, m.receiver).is_some_and(|text| text.is_empty())
        || matches!(cx.kind(m.receiver), ExprKind::Array(es) if es.is_empty());
    if n <= 1 && is_empty {
        return;
    }
    if n <= 1 {
        let message = format!(
            "`{}` called with `{n}` split{}",
            m.name,
            if n == 1 { "" } else { "s" }
        );
        let note = if n == 0 {
            "the resulting iterator will always return `None`"
        } else {
            "the resulting iterator will always return the entire string followed by `None`"
        };
        cx.lint(
            e,
            Finding::new(SUSPICIOUS_SPLITN, cx.span(e), message).note(note),
        );
        return;
    }
    // Only the first part of it is taken.
    let is_first = cx.role(e) == Role::Receiver
        && cx.parent(e).and_then(|parent| cx.std_call(parent)) == Some("Iterator::next");
    if is_first && cx.wants(NEEDLESS_SPLITN) {
        let instead = if m.name == "splitn" {
            "split"
        } else {
            "rsplit"
        };
        let base = cx.text_at(m.receiver, Prec::Postfix, cx.span(e));
        let pat = cx.text_in(m.args[1], cx.span(e));
        cx.replace(
            NEEDLESS_SPLITN,
            e,
            &format!("unnecessary use of `{}`", m.name),
            "try",
            format!("{base}.{instead}({pat})"),
        );
    }
}

/// `s.as_bytes().len()`
fn needless_bytes(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    let Some(bytes) = cx.method(m.receiver) else {
        return;
    };
    let is_text = cx.peel_refs(cx.ty_adjusted(bytes.receiver)) == Type::STR
        || cx.is(cx.peel_refs(cx.ty(bytes.receiver)), "String");
    if matches!(
        cx.std_call(m.receiver),
        Some("str::as_bytes" | "String::as_bytes" | "str::bytes")
    ) && is_text
        && !cx.is_macro(bytes.receiver)
    {
        let base = cx.text_at(bytes.receiver, Prec::Postfix, cx.span(e));
        cx.replace(
            NEEDLESS_AS_BYTES,
            e,
            "needless call to `as_bytes`",
            &format!("`{}()` can be called directly on strings", m.name),
            format!("{base}.{}()", m.name),
        );
    }
}

/// `x.trim().split('\n')`
fn split_newline(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    if !cx.wants(STR_SPLIT_AT_NEWLINE)
        || cx.std_call(m.receiver) != Some("str::trim")
        || cx
            .method(m.receiver)
            .is_none_or(|trim| cx.is_constant(trim.receiver))
        || !cx
            .lit(m.args[0])
            .is_some_and(|lit| matches!(lit.symbol.as_str(), "\\n" | "\\r\\n"))
    {
        return;
    }
    let Some(trim) = cx.method(m.receiver) else {
        return;
    };
    let base = cx.text_at(trim.receiver, Prec::Postfix, cx.span(e));
    let message = "using `str.trim().split()` with hard-coded newlines";
    let help = "use `str.lines()` instead";
    cx.replace_maybe(
        STR_SPLIT_AT_NEWLINE,
        e,
        message,
        help,
        format!("{base}.lines()"),
    );
}

/// `"abc".chars().any(|c| c == x)`
fn str_chars_any(cx: &BodyCx<'_>, e: ExprId, name: &str, m: Method<'_>) {
    if name != "Iterator::any" || !cx.wants(STRING_LIT_CHARS_ANY) || !cx.msrv(1, 42) {
        return;
    }
    let Some(chars) = cx.std_method(m.receiver, "str::chars") else {
        return;
    };
    let Some(text) = string_lit(cx, chars.receiver) else {
        return;
    };
    let Some((pat, body)) = cx.closure1(m.args[0]) else {
        return;
    };
    let ExprKind::Binary(BinOpKind::Eq, a, b) = cx.kind(cx.peel_blocks(body)) else {
        return;
    };
    let Some(local) = cx.pat_local(pat) else {
        return;
    };
    let value = match (cx.local(*a) == Some(local), cx.local(*b) == Some(local)) {
        (true, false) => *b,
        (false, true) => *a,
        _ => return,
    };
    if text.is_empty() {
        return;
    }
    let mut chars: Vec<char> = text.replace("\\\\", "\\").chars().collect();
    chars.sort_unstable();
    let cases: Vec<String> = chars.iter().map(|c| format!("{c:?}")).collect();
    let text = format!(
        "matches!({}, {})",
        cx.text_in(value, cx.span(e)),
        cases.join(" | ")
    );
    let message =
        "usage of `.chars().any(...)` to check if a char matches any from a string literal";
    let help = "use `matches!(...)` instead";
    cx.replace(STRING_LIT_CHARS_ANY, e, message, help, text);
}

/// `s.split("x")`
fn char_pattern(cx: &BodyCx<'_>, e: ExprId, name: &str, m: Method<'_>) {
    let Some(method) = name.strip_prefix("str::") else {
        return;
    };
    let at = match method {
        "contains" | "starts_with" | "ends_with" | "find" | "rfind" | "split" | "rsplit"
        | "split_terminator" | "rsplit_terminator" | "matches" | "rmatches" | "match_indices"
        | "rmatch_indices" | "trim_start_matches" | "trim_end_matches" | "split_inclusive"
        | "split_once" | "rsplit_once" | "replace" => 0,
        "splitn" | "rsplitn" => 1,
        _ => return,
    };
    let Some(&arg) = m.args.get(at) else { return };
    if cx.wants(SINGLE_CHAR_PATTERN)
        && let Some(c) = one_char(cx, arg)
    {
        let finding = Finding::new(
            SINGLE_CHAR_PATTERN,
            cx.span(arg),
            "single-character string constant used as pattern",
        );
        let help = "consider using a `char`";
        cx.lint(
            e,
            finding.suggest(help, cx.span(arg), c, Applicability::Exact),
        );
    }
    manual_char_comparison(cx, e, arg);
}

/// `s.split(|c| c == 'x' || c == 'y')`
fn manual_char_comparison(cx: &BodyCx<'_>, e: ExprId, arg: ExprId) {
    // A slice of characters would do, but an array only since 1.59: that's what's suggested.
    if !cx.wants(MANUAL_PATTERN_CHAR_COMPARISON) || cx.span(arg).from_expansion() {
        return;
    }
    let Some((pat, body)) = cx.closure1(arg) else {
        return;
    };
    let Some(local) = cx.pat_local(pat) else {
        return;
    };
    fn chars(cx: &BodyCx<'_>, e: ExprId, local: LocalId, out: &mut Vec<ExprId>) -> bool {
        match cx.kind(cx.peel_blocks(e)) {
            ExprKind::Binary(BinOpKind::Or, a, b) => {
                chars(cx, *a, local, out) && chars(cx, *b, local, out)
            }
            ExprKind::Binary(BinOpKind::Eq, a, b) => {
                let value = match (cx.local(*a) == Some(local), cx.local(*b) == Some(local)) {
                    (true, false) => *b,
                    (false, true) => *a,
                    _ => return false,
                };
                out.push(value);
                cx.is_pure(value) && matches!(cx.kind(value), ExprKind::Lit(_) | ExprKind::Path(_))
            }
            _ => false,
        }
    }
    let mut found = Vec::new();
    if cx.is_macro(cx.peel_blocks(body)) || !chars(cx, body, local, &mut found) {
        return;
    }
    let span = cx.span(arg);
    if found.len() > 1 && !cx.msrv(1, 58) {
        return;
    }
    let texts: Vec<&str> = found.iter().map(|&c| cx.text_in(c, span)).collect();
    let (help, text) = match texts.as_slice() {
        [one] => ("consider using a `char`", (*one).to_owned()),
        _ if cx.msrv(1, 59) => (
            "consider using an array of `char`",
            format!("[{}]", texts.join(", ")),
        ),
        _ => (
            "consider using a slice of `char`",
            format!("&[{}]", texts.join(", ")),
        ),
    };
    let finding = Finding::new(
        MANUAL_PATTERN_CHAR_COMPARISON,
        span,
        "this manual char comparison can be written more succinctly",
    );
    cx.lint(e, finding.suggest(help, span, text, Applicability::Exact));
}

/// `s.chars().next() == Some('x')`
pub fn chars_cmp(cx: &BodyCx<'_>, e: ExprId, op: BinOpKind, a: ExprId, b: ExprId) {
    if !matches!(op, BinOpKind::Eq | BinOpKind::Ne) || cx.span(e).from_expansion() {
        return;
    }
    let not = if op == BinOpKind::Ne { "!" } else { "" };
    let span = cx.span(e);
    let (call, value) = match cx.wrapped(b) {
        Some(("Some", value)) => (a, value),
        _ => match cx.std_method(a, "Option::unwrap") {
            Some(unwrap) if cx.lit(b).is_some() => (unwrap.receiver, b),
            _ => return,
        },
    };
    let Some(last) = cx.method(call) else { return };
    let Some(chars) = cx.std_method(last.receiver, "str::chars") else {
        return;
    };
    let (lint, instead) = match cx.std_call(call) {
        Some("Iterator::next") => (CHARS_NEXT_CMP, "starts_with"),
        Some("Iterator::last" | "DoubleEndedIterator::next_back") => (CHARS_LAST_CMP, "ends_with"),
        _ => return,
    };
    let message = format!("you should use the `{instead}` method");
    let base = cx.text_at(chars.receiver, Prec::Postfix, span);
    let text = format!("{not}{base}.{instead}({})", cx.text_in(value, span));
    cx.replace(lint, e, &message, "like this", text);
}
