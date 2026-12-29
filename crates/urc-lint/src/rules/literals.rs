//! How literals are written. Ported from clippy's `literals`, `misc_early`, `raw_strings`,
//! `octal_escapes`, `almost_complete_range` and `needless_parens_on_range_literals`.

use crate::diag::{Applicability, Finding};
use crate::early::EarlyCx;
use crate::lint::{self, LintId};
use crate::tree::SpanExt;
use urc_span::Span;
use urc_syntax::ast::*;
use urc_syntax::token::LitKind;

pub fn check(cx: &mut EarlyCx<'_>, e: &Expr) {
    match &e.kind {
        ExprKind::Lit(lit) => literal(cx, e.span, lit),
        ExprKind::FormatArgs(args) => {
            let span = args.template.span;
            if let ExprKind::Lit(lit) = &args.template.kind
                && let LitKind::StrRaw(hashes) = lit.kind
                && cx.text(span).starts_with('r')
            {
                raw_string(cx, lit.symbol.as_str(), span, 1, hashes, "string");
            }
        }
        ExprKind::Range(start, end, limits) => {
            if let (Some(start), Some(end), RangeLimits::HalfOpen) = (start, end, limits) {
                let between = Span {
                    lo: start.span.hi,
                    hi: end.span.lo,
                    ..e.span
                };
                almost_complete_range(cx, e.span, start, end, between);
            }
            if let Some(start) = start {
                range_literal(cx, start, true);
            }
            if let Some(end) = end {
                range_literal(cx, end, false);
            }
        }
        _ => {}
    }
}

pub fn pattern(cx: &mut EarlyCx<'_>, pat: &Pat) {
    if let PatKind::Range(Some(start), Some(end), RangeEnd::Excluded) = &pat.kind {
        let between = Span {
            lo: start.span.hi,
            hi: end.span.lo,
            ..pat.span
        };
        almost_complete_range(cx, pat.span, start, end, between);
    }
}

fn literal(cx: &mut EarlyCx<'_>, span: Span, lit: &Lit) {
    let text = cx.text(span);
    match lit.kind {
        LitKind::Integer | LitKind::Float if text.starts_with(|c: char| c.is_ascii_digit()) => {
            number(cx, span, lit, text)
        }
        LitKind::Str => octal_escapes(cx, span, lit.symbol.as_str(), 1),
        LitKind::ByteStr | LitKind::CStr => octal_escapes(cx, span, lit.symbol.as_str(), 2),
        LitKind::StrRaw(hashes) if text.starts_with('r') => {
            raw_string(cx, lit.symbol.as_str(), span, 1, hashes, "string")
        }
        LitKind::ByteStrRaw(hashes) if text.starts_with("br") => {
            raw_string(cx, lit.symbol.as_str(), span, 2, hashes, "byte string")
        }
        LitKind::CStrRaw(hashes) if text.starts_with("cr") => {
            raw_string(cx, lit.symbol.as_str(), span, 2, hashes, "C string")
        }
        _ => {}
    }
}

fn digits_value(digits: &str, radix: u32) -> Option<u128> {
    u128::from_str_radix(&digits.replace('_', ""), radix).ok()
}

fn number(cx: &mut EarlyCx<'_>, span: Span, lit: &Lit, text: &str) {
    let suffix = lit.suffix.as_str();
    let is_float = lit.kind == LitKind::Float;
    let mut number = Number::new(text, suffix, is_float);
    let value = digits_value(number.integer, number.radix);
    if !is_float || !suffix.is_empty() {
        suffix_style(
            cx,
            span,
            text,
            suffix,
            if is_float { "float" } else { "integer" },
        );
    }
    if !is_float {
        if number.radix == 16 {
            mixed_case(cx, span, number.integer, suffix);
        } else if number.radix == 10 && value.is_some_and(|v| v != 0) && text.starts_with('0') {
            zero_prefixed(cx, span, text);
        }
    }
    if mistyped_suffix(cx, span, &mut number) {
        return;
    }
    if !span.from_expansion()
        && let Err((lint, message)) = groupings(cx, &number)
    {
        let finding = Finding::new(lint, span, message);
        cx.emit(finding.suggest("consider", span, number.format(), Applicability::Maybe));
    }
    if let Some(value) = value
        && !is_float
        && number.radix == 10
        && value >= u128::from(cx.inputs.conf.literal_representation_threshold)
    {
        let digits = format!("{value:X}");
        if is_better_in_hex(&digits) {
            let text = Number {
                prefix: "0x",
                radix: 16,
                integer: &digits,
                ..number
            }
            .format();
            let message = "integer literal has a better hexadecimal representation";
            let finding = Finding::new(lint::DECIMAL_LITERAL_REPRESENTATION, span, message);
            cx.emit(finding.suggest("consider", span, text, Applicability::Maybe));
        }
    }
}

fn suffix_style(cx: &mut EarlyCx<'_>, span: Span, text: &str, suffix: &str, kind: &str) {
    if suffix.is_empty() {
        return;
    }
    let Some(digits) = text.strip_suffix(suffix) else {
        return;
    };
    let (lint, how, help, better) = match digits.strip_suffix('_') {
        Some(digits) => (
            lint::SEPARATED_LITERAL_SUFFIX,
            "should not be separated by an underscore",
            "remove the underscore",
            format!("{digits}{suffix}"),
        ),
        None => (
            lint::UNSEPARATED_LITERAL_SUFFIX,
            "should be separated by an underscore",
            "add an underscore",
            format!("{digits}_{suffix}"),
        ),
    };
    cx.replace(
        lint,
        span,
        &format!("{kind} type suffix {how}"),
        help,
        better,
    );
}

fn mixed_case(cx: &mut EarlyCx<'_>, span: Span, digits: &str, suffix: &str) {
    let has = |range: std::ops::RangeInclusive<u8>| digits.bytes().any(|b| range.contains(&b));
    if has(b'a'..=b'f') && has(b'A'..=b'F') {
        let suffix = match suffix {
            "" => String::new(),
            suffix => format!("_{suffix}"),
        };
        let (lower, upper) = (digits.to_lowercase(), digits.to_uppercase());
        let message = "inconsistent casing in hexadecimal literal";
        let finding = Finding::new(lint::MIXED_CASE_HEX_LITERALS, span, message);
        cx.emit(finding.help(format!(
            "consider using `0x{lower}{suffix}` or `0x{upper}{suffix}`"
        )));
    }
}

fn zero_prefixed(cx: &mut EarlyCx<'_>, span: Span, text: &str) {
    let digits = text.trim_start_matches(['_', '0']);
    let mut finding = Finding::new(
        lint::ZERO_PREFIXED_LITERAL,
        span,
        "this is a decimal constant",
    )
    .suggest(
        "if you mean to use a decimal constant, remove the `0` to avoid confusion",
        span,
        digits,
        Applicability::Maybe,
    );
    if !text.contains(['8', '9']) {
        let help = "if you mean to use an octal constant, use `0o`";
        finding = finding.suggest(help, span, format!("0o{digits}"), Applicability::Maybe);
    }
    cx.emit(finding);
}

/// `1_u8` typed as `1_8`.
fn mistyped_suffix(cx: &mut EarlyCx<'_>, span: Span, number: &mut Number<'_>) -> bool {
    if !number.suffix.is_empty() || number.exponent.is_none() && number.fraction.is_some() {
        return false;
    }
    let radix = number.radix;
    let part = match &mut number.exponent {
        Some((_, exponent)) => exponent,
        None => &mut number.integer,
    };
    let Some((main, last)) = part.rsplit_once('_') else {
        return false;
    };
    let Ok(bits @ (8 | 16 | 32 | 64)) = last.parse::<u32>() else {
        return false;
    };
    let kind = if number.fraction.is_some() || span_is_float(number.exponent) {
        if bits < 32 {
            return false;
        }
        'f'
    } else {
        match digits_value(main, radix) {
            Some(value) if value >> (bits - 1) == 0 => 'i',
            Some(value) if value >> bits == 0 => 'u',
            _ => return false,
        }
    };
    match &mut number.exponent {
        Some((_, exponent)) => *exponent = main,
        None => number.integer = main,
    }
    let text = format!("{}_{kind}{last}", number.format());
    let finding = Finding::new(
        lint::MISTYPED_LITERAL_SUFFIXES,
        span,
        "mistyped literal suffix",
    );
    cx.emit(finding.suggest("did you mean to write", span, text, Applicability::Maybe));
    true
}

fn span_is_float(exponent: Option<(&str, &str)>) -> bool {
    exponent.is_some()
}

type Grouping = Result<Option<usize>, (LintId, &'static str)>;

fn groupings(cx: &EarlyCx<'_>, number: &Number<'_>) -> Grouping {
    if number.radix == 16 && number.fraction.is_none() {
        let groups = number.integer.split('_').map(str::len);
        if groups.eq([8, 4, 4, 4, 12]) {
            return Ok(None);
        }
    }
    let whole = group_size(number.integer.split('_'), number.radix, true)?;
    let Some(fraction) = number.fraction else {
        return Ok(None);
    };
    let has_limit = cx.inputs.conf.unreadable_literal_lint_fractions;
    let part = group_size(fraction.rsplit('_'), number.radix, has_limit)?;
    let is_consistent = match (whole, part) {
        (None, None) => true,
        (Some(size), None) => fraction.len() <= size,
        (None, Some(size)) => number.integer.len() <= size,
        (Some(a), Some(b)) => a == b,
    };
    match is_consistent {
        true => Ok(None),
        false => Err(INCONSISTENT),
    }
}

const INCONSISTENT: (LintId, &str) = (
    lint::INCONSISTENT_DIGIT_GROUPING,
    "digits grouped inconsistently by underscores",
);

fn group_size<'a>(groups: impl Iterator<Item = &'a str>, radix: u32, has_limit: bool) -> Grouping {
    let sizes: Vec<usize> = groups.map(str::len).collect();
    match (radix, &sizes[..]) {
        (8 | 16, [first, second, rest @ ..])
            if first > second || rest.iter().any(|size| size != second) =>
        {
            Err((
                lint::UNUSUAL_BYTE_GROUPINGS,
                "digits of hex, binary or octal literal not in groups of equal size",
            ))
        }
        (10, [first, second, rest @ ..]) => {
            if first > second || rest.iter().any(|size| size != second) {
                Err(INCONSISTENT)
            } else if *second > 4 {
                Err((lint::LARGE_DIGIT_GROUPS, "digit groups should be smaller"))
            } else {
                Ok(Some(*second))
            }
        }
        (_, [first, rest @ ..]) if *first > 5 && has_limit && (radix != 2 || rest.is_empty()) => {
            Err((lint::UNREADABLE_LITERAL, "long literal lacking separators"))
        }
        _ => Ok(None),
    }
}

/// Whether most of the digits say the same: `0x7FFF`, `0x8000`, `0xF00F`.
fn is_better_in_hex(digits: &str) -> bool {
    let (first, rest) = digits.split_at(1);
    if rest.is_empty() {
        return matches!(first, "1" | "2" | "4" | "8" | "3" | "7" | "F");
    }
    let middle = match digits.len() {
        ..4 => rest,
        _ => &rest[..rest.len() - 1],
    };
    let all = |text: &str, digits: &[char]| text.chars().all(|c| digits.contains(&c));
    matches!(first, "1" | "2" | "4" | "8") && all(middle, &['0'])
        || matches!(first, "1" | "3" | "7" | "F") && all(middle, &['F'])
        || digits.len() >= 4 && matches!(first, "7" | "F") && all(rest, &['0', 'F'])
}

/// The parts of a number as it's written.
#[derive(Clone, Copy)]
struct Number<'a> {
    prefix: &'a str,
    radix: u32,
    integer: &'a str,
    fraction: Option<&'a str>,
    /// With what's in front of it: `e` or `_e`.
    exponent: Option<(&'a str, &'a str)>,
    suffix: &'a str,
}

impl<'a> Number<'a> {
    fn new(text: &'a str, suffix: &'a str, is_float: bool) -> Number<'a> {
        let digits = match text.strip_suffix(suffix) {
            Some(digits) if !suffix.is_empty() => digits.strip_suffix('_').unwrap_or(digits),
            _ => text,
        };
        let radix = match digits.get(..2) {
            Some("0x") => 16,
            Some("0b") => 2,
            Some("0o") => 8,
            _ => 10,
        };
        let (prefix, digits) = digits.split_at(if radix == 10 { 0 } else { 2 });
        let mut number = Number {
            prefix,
            radix,
            integer: digits,
            fraction: None,
            exponent: None,
            suffix,
        };
        if is_float {
            if let Some(at) = digits.find(['e', 'E']) {
                let start = digits[..at].strip_suffix('_').map_or(at, str::len);
                number.exponent = Some((&digits[start..=at], &digits[at + 1..]));
                number.integer = &digits[..start];
            }
            if let Some((integer, fraction)) = number.integer.split_once('.') {
                (number.integer, number.fraction) = (integer, Some(fraction));
            }
        }
        number
    }

    fn format(&self) -> String {
        let size = if matches!(self.radix, 2 | 16) { 4 } else { 3 };
        let mut text = self.prefix.to_owned();
        group(&mut text, self.integer, size, true, self.radix == 16);
        if let Some(fraction) = self.fraction {
            text.push('.');
            group(&mut text, fraction, size, false, false);
        }
        if let Some((separator, exponent)) = self.exponent {
            if !exponent.is_empty() && exponent != "0" {
                text.push_str(separator);
                group(&mut text, exponent, size, true, false);
            } else if exponent == "0" && self.fraction.is_none() && self.suffix.is_empty() {
                text.push_str(".0");
            }
        }
        if !self.suffix.is_empty() {
            if text.ends_with('.') {
                text.push('0');
            }
            text.push('_');
            text.push_str(self.suffix);
        }
        text
    }
}

fn group(text: &mut String, digits: &str, size: usize, from_end: bool, pad: bool) {
    let mut digits: Vec<char> = digits.chars().filter(|c| *c != '_').collect();
    if matches!(digits.first(), Some('-' | '+')) {
        text.push(digits.remove(0));
    }
    if pad && !digits.is_empty() {
        let missing = digits.len().next_multiple_of(size) - digits.len();
        digits.splice(..0, std::iter::repeat_n('0', missing));
    }
    let offset = if from_end {
        (size - digits.len() % size) % size
    } else {
        0
    };
    for (at, digit) in digits.into_iter().enumerate() {
        if at > 0 && (at + offset) % size == 0 {
            text.push('_');
        }
        text.push(digit);
    }
}

fn octal_escapes(cx: &mut EarlyCx<'_>, span: Span, symbol: &str, start: u32) {
    let bytes = symbol.as_bytes();
    let mut at = 0;
    while at < bytes.len() {
        if bytes[at] != b'\\' {
            at += 1;
            continue;
        }
        let escape = at;
        at += 2;
        if bytes.get(escape + 1) != Some(&b'0') {
            continue;
        }
        let digits = bytes[at..]
            .iter()
            .take(2)
            .take_while(|b| matches!(b, b'0'..=b'7'))
            .count();
        if digits == 0 {
            continue;
        }
        at += digits;
        let lo = span.lo + start + escape as u32;
        let here = span.with_lo(lo).with_hi(lo + 2 + digits as u32);
        if cx.text(here) != &symbol[escape..at] {
            return;
        }
        let number = &symbol[at - digits..at];
        let value = u32::from_str_radix(number, 8).unwrap_or_default();
        let finding = Finding::new(
            lint::OCTAL_ESCAPES,
            here,
            "octal-looking escape in a literal",
        )
        .help("octal escapes are not supported, `\\0` is always null")
        .suggest(
            "if an octal escape is intended, use a hex escape instead",
            here,
            format!("\\x{value:02x}"),
            Applicability::Maybe,
        )
        .suggest(
            "if a null escape is intended, disambiguate using",
            here,
            format!("\\x00{number:0>2}"),
            Applicability::Maybe,
        );
        cx.emit(finding);
    }
}

fn raw_string(cx: &mut EarlyCx<'_>, text: &str, span: Span, prefix: u32, hashes: u8, kind: &str) {
    let hashes = u32::from(hashes);
    let edits = |keep: u32, from: u32| {
        let start = span.with_lo(from).with_hi(span.lo + prefix + hashes);
        let start = match from {
            from if from == span.lo + prefix => start.with_hi(from + hashes - keep),
            _ => start,
        };
        let mut edits = vec![(start, String::new())];
        if hashes > keep {
            edits.push((span.with_lo(span.hi - (hashes - keep)), String::new()));
        }
        edits
    };
    if !text.contains(['\\', '"']) {
        if cx.is_on(lint::NEEDLESS_RAW_STRINGS) {
            let message = "unnecessary raw string literal";
            let help = format!("use a plain {kind} literal instead");
            let finding = Finding::new(lint::NEEDLESS_RAW_STRINGS, span, message);
            let edits = edits(0, span.lo + prefix - 1);
            cx.emit(finding.suggest_all(help, edits, Applicability::Exact));
            return;
        }
    }
    let mut needed = (text.split('"').skip(1))
        .map(|after| 1 + after.bytes().take_while(|b| *b == b'#').count() as u32)
        .max()
        .unwrap_or(0);
    if cx.inputs.conf.allow_one_hash_in_raw_strings {
        needed = needed.max(1);
    }
    if needed < hashes {
        let message = "unnecessary hashes around raw string literal";
        let help = match hashes - needed {
            _ if needed == 0 => format!("remove all the hashes around the {kind} literal"),
            1 => format!("remove one hash from both sides of the {kind} literal"),
            n => format!("remove {n} hashes from both sides of the {kind} literal"),
        };
        let finding = Finding::new(lint::NEEDLESS_RAW_STRING_HASHES, span, message);
        let edits = edits(needed, span.lo + prefix);
        cx.emit(finding.suggest_all(help, edits, Applicability::Exact));
    }
}

fn peel(mut e: &Expr) -> &Expr {
    while let ExprKind::Paren(inner) = &e.kind {
        e = inner;
    }
    e
}

fn almost_complete_range(
    cx: &mut EarlyCx<'_>,
    span: Span,
    start: &Expr,
    end: &Expr,
    between: Span,
) {
    let letter = |e: &Expr| match &peel(e).kind {
        ExprKind::Lit(lit) if matches!(lit.kind, LitKind::Char | LitKind::Byte) => Some(lit.symbol),
        _ => None,
    };
    let (Some(start), Some(end)) = (letter(start), letter(end)) else {
        return;
    };
    if !matches!(
        (start.as_str(), end.as_str()),
        ("a", "z") | ("A", "Z") | ("0", "9")
    ) {
        return;
    }
    let mut finding = Finding::new(
        lint::ALMOST_COMPLETE_RANGE,
        span,
        "almost complete ascii range",
    );
    let text = cx.text(between);
    if cx.msrv(1, 26) && text.contains("..") {
        let better = text.replacen("..", "..=", 1);
        finding = finding.suggest(
            "use an inclusive range",
            between,
            better,
            Applicability::Maybe,
        );
    }
    cx.emit(finding);
}

fn range_literal(cx: &mut EarlyCx<'_>, e: &Expr, is_start: bool) {
    let ExprKind::Paren(_) = e.kind else { return };
    let ExprKind::Lit(lit) = &peel(e).kind else {
        return;
    };
    if is_start && lit.kind == LitKind::Float && lit.suffix.as_str().is_empty() {
        return;
    }
    let message = "needless parenthesis on range literals can be removed";
    let text = cx.text(lit.span).to_owned();
    if cx.text(e.span).trim_matches(['(', ')', ' ']) != text {
        return;
    }
    cx.replace(
        lint::NEEDLESS_PARENS_ON_RANGE_LITERALS,
        e.span,
        message,
        "try",
        text,
    );
}
