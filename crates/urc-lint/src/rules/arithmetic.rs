//! Arithmetic that has a method or a constant, and comparisons of numbers. After clippy's
//! `approx_const`, `float_literal`, `manual_abs_diff`, `manual_clamp`, `minmax`, `manual_bits`,
//! `manual_float_methods`, `manual_rotate`, `implicit_saturating_add`, `bit_width`,
//! `manual_slice_size_calculation`, `panicking_overflow_checks`, `ptr::ptr_eq`,
//! `needless_nonzero_get`, `assertions_on_constants`, `bool_assert_comparison`,
//! `operators::{const_comparisons, duration_subsec, float_equality_without_abs}` and
//! `methods::{manual_saturating_arithmetic, unnecessary_min_or_max,
//! useless_nonzero_new_unchecked}`.

use super::methods::strings::macro_name;
use crate::consts::Value;
use crate::cx::{BodyCx, Method, Prec};
use crate::diag::{Applicability, Finding};
use crate::lint::*;
use crate::tree::SpanExt;
use std::cmp::Ordering;
use urc_hir::*;
use urc_syntax::token::LitKind;
use urc_ty::{Ty as Type, TyKind as Kind};

/// With as many digits as have to be there.
const CONSTANTS: [(f64, &str, usize); 19] = {
    use std::f64::consts as f64;
    [
        (f64::E, "E", 4),
        (f64::FRAC_1_PI, "FRAC_1_PI", 4),
        (f64::FRAC_1_SQRT_2, "FRAC_1_SQRT_2", 5),
        (f64::FRAC_2_PI, "FRAC_2_PI", 5),
        (f64::FRAC_2_SQRT_PI, "FRAC_2_SQRT_PI", 5),
        (f64::FRAC_PI_2, "FRAC_PI_2", 5),
        (f64::FRAC_PI_3, "FRAC_PI_3", 5),
        (f64::FRAC_PI_4, "FRAC_PI_4", 5),
        (f64::FRAC_PI_6, "FRAC_PI_6", 5),
        (f64::FRAC_PI_8, "FRAC_PI_8", 5),
        (f64::LN_2, "LN_2", 5),
        (f64::LN_10, "LN_10", 5),
        (f64::LOG10_2, "LOG10_2", 5),
        (f64::LOG2_10, "LOG2_10", 5),
        (f64::LOG10_E, "LOG10_E", 5),
        (f64::LOG2_E, "LOG2_E", 5),
        (f64::PI, "PI", 3),
        (f64::SQRT_2, "SQRT_2", 5),
        (f64::TAU, "TAU", 3),
    ]
};

pub fn literal(cx: &BodyCx<'_>, e: ExprId, lit: &Lit) {
    if lit.kind != LitKind::Float {
        return;
    }
    let digits = lit.symbol.as_str().replace('_', "");
    let Ok(value) = digits.parse::<f64>() else {
        return;
    };
    let since = |name: &str| match name {
        "LOG10_2" | "LOG2_10" => cx.msrv(1, 43),
        "TAU" => cx.msrv(1, 47),
        _ => true,
    };
    let is_approximate = |constant: f64, least: usize| {
        if digits.len() <= least {
            return false;
        }
        let short = value.to_string();
        short.len() > least && constant.to_string().starts_with(&short)
            || digits == format!("{constant:.*}", digits.len().saturating_sub(2))
    };
    if cx.wants(APPROX_CONSTANT)
        && let Some((_, name, _)) = CONSTANTS
            .iter()
            .find(|(constant, name, least)| is_approximate(*constant, *least) && since(name))
    {
        let module = match lit.suffix.as_str() {
            "" => "f{32, 64}",
            suffix => suffix,
        };
        let finding = Finding::new(
            APPROX_CONSTANT,
            cx.span(e),
            format!("approximate value of `{module}::consts::{name}` found"),
        );
        cx.lint(e, finding.help("consider using the constant directly"));
    }
    precision(cx, e, lit, &digits);
}

fn precision(cx: &BodyCx<'_>, e: ExprId, lit: &Lit, digits: &str) {
    if !cx.wants(EXCESSIVE_PRECISION) && !cx.wants(LOSSY_FLOAT_LITERAL) {
        return;
    }
    let count = |text: &str| {
        let significant = text
            .chars()
            .filter(|c| !matches!(c, '-' | '.'))
            .take_while(|c| !matches!(c, 'e' | 'E'));
        significant.skip_while(|&c| c == '0').count()
    };
    let has_exponent = digits.contains(['e', 'E']);
    let format = |value: &dyn Fn(bool) -> String| match (has_exponent, digits.contains('E')) {
        (true, true) => value(true).replace('e', "E"),
        (exponent, _) => value(exponent),
    };
    let (max, shown, is_whole) = match cx.ty(e) {
        Type::F32 => {
            let Ok(value) = digits.parse::<f32>() else {
                return;
            };
            if value.is_infinite() {
                return;
            }
            let shown = format(&|exponent| {
                if exponent {
                    format!("{value:e}")
                } else {
                    value.to_string()
                }
            });
            (6, shown, value.fract() == 0.0)
        }
        Type::F64 => {
            let Ok(value) = digits.parse::<f64>() else {
                return;
            };
            if value.is_infinite() {
                return;
            }
            let shown = format(&|exponent| {
                if exponent {
                    format!("{value:e}")
                } else {
                    value.to_string()
                }
            });
            (15, shown, value.fract() == 0.0)
        }
        _ => return,
    };
    let suffix = match lit.suffix.as_str() {
        "" => String::new(),
        suffix => format!("_{suffix}"),
    };
    if is_whole && !has_exponent {
        if digits.split('.').next() != Some(&shown) {
            let message =
                "literal cannot be represented as the underlying type without loss of precision";
            let end = if suffix.is_empty() { ".0" } else { "" };
            let text = format!("{}{end}{suffix}", grouped(&shown));
            let help = "consider changing the type or replacing it with";
            cx.replace(LOSSY_FLOAT_LITERAL, e, message, help, text);
        }
    } else if count(digits) > max && count(&shown) < count(digits) {
        let is_const =
            matches!(cx.body.kind, BodyKind::Const | BodyKind::Static) && cx.body.value == e;
        if is_const && count(digits) as u64 >= cx.inputs.conf.const_literal_digits_threshold {
            return;
        }
        let text = format!("{}{suffix}", grouped(&shown));
        let help = "consider changing the type or truncating it to";
        cx.replace(
            EXCESSIVE_PRECISION,
            e,
            "float has excessive precision",
            help,
            text,
        );
    }
}

/// `1234.5678` as `1_234.567_8`
fn grouped(number: &str) -> String {
    let (mantissa, exponent) = match number.find(['e', 'E']) {
        Some(at) => number.split_at(at),
        None => (number, ""),
    };
    let (whole, fraction) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    let mut out = String::new();
    for (index, c) in whole.chars().enumerate() {
        if index > 0 && (whole.len() - index).is_multiple_of(3) && whole.len() > 4 {
            out.push('_');
        }
        out.push(c);
    }
    if !fraction.is_empty() {
        out.push('.');
        for (index, c) in fraction.chars().enumerate() {
            if index > 0 && index % 3 == 0 {
                out.push('_');
            }
            out.push(c);
        }
    }
    out + exponent
}

pub fn method(cx: &BodyCx<'_>, e: ExprId) {
    let (Some(name), Some(m)) = (cx.std_call(e), cx.method(e)) else {
        return;
    };
    match name {
        "Option::unwrap_or" | "Option::unwrap_or_else" | "Option::unwrap_or_default" => {
            saturating(cx, e, m)
        }
        "NonZero::get" => nonzero(cx, e, m),
        _ => {}
    }
    bounds(cx, e);
}

pub fn call(cx: &BodyCx<'_>, e: ExprId, args: &[ExprId]) {
    bounds(cx, e);
    if cx.std_call(e) == Some("NonZero::new_unchecked")
        && let &[value] = args
        && cx.msrv(1, 83)
        && matches!(cx.constant(value), Some(Value::Int(value)) if value != 0)
        && (matches!(cx.body.kind, BodyKind::Const | BodyKind::Static)
            || cx
                .around(e)
                .any(|up| matches!(cx.kind(up), ExprKind::ConstBlock(_))))
        && !cx.around(e).take(3).any(|up| cx.span(up).from_expansion())
    {
        let message =
            "`NonZero::new()` and `Option::unwrap()` can be safely used in a `const` context";
        let ExprKind::Call(f, _) = cx.kind(e) else {
            return;
        };
        let text = format!(
            "{}({}).unwrap()",
            cx.text(*f).replace("new_unchecked", "new"),
            cx.text(value)
        );
        cx.replace_maybe(
            USELESS_NONZERO_NEW_UNCHECKED,
            e,
            message,
            "use instead",
            text,
        );
    }
}

/// The largest or smallest value of its type.
fn is_extreme(cx: &BodyCx<'_>, e: ExprId, is_max: bool) -> bool {
    let ty = cx.ty(e);
    let e = match cx.std_call(e) {
        Some(name) if name.ends_with("::max_value") => return is_max,
        Some(name) if name.ends_with("::min_value") => return !is_max,
        _ => e,
    };
    let Some((min, max)) = cx.int_range(ty) else {
        return false;
    };
    match cx.constant(e) {
        Some(Value::Int(value)) if is_max => u128::try_from(value) == Ok(max),
        Some(Value::Int(value)) => value == min,
        Some(Value::Big(value)) => is_max && value == max,
        _ => false,
    }
}

/// `x.checked_add(y).unwrap_or(u32::MAX)`
fn saturating(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    let ty = cx.ty(e);
    if !cx.wants(MANUAL_SATURATING_ARITHMETIC)
        || cx.int_range(ty).is_none()
        || cx.span(e).from_expansion()
    {
        return;
    }
    let Some(checked) = cx
        .method(m.receiver)
        .filter(|checked| checked.args.len() == 1)
    else {
        return;
    };
    let kind = match checked.name {
        "checked_add" => "add",
        "checked_sub" => "sub",
        "checked_mul" => "mul",
        _ => return,
    };
    let is_signed = ty.is_signed();
    if checked.args.iter().any(|&arg| cx.ty(arg) != ty) {
        return;
    }
    let goes_up = match (kind, is_signed) {
        ("mul", true) => return,
        ("sub", false) => false,
        (_, false) => true,
        _ => match cx.value(checked.args[0]) {
            Some(Value::Int(value)) if value != 0 => (value > 0) == (kind == "add"),
            _ => return,
        },
    };
    let is_right = match m.name {
        "unwrap_or" => is_extreme(cx, m.args[0], goes_up),
        "unwrap_or_else" => match cx.kind(m.args[0]) {
            ExprKind::Path(_) => match cx.std_path(m.args[0]) {
                Some(path) if path.ends_with("::max_value") => goes_up,
                Some(path) if path.ends_with("::min_value") => !goes_up,
                _ => false,
            },
            _ => cx
                .closure0(m.args[0])
                .is_some_and(|body| is_extreme(cx, body, goes_up)),
        },
        _ => !is_signed && !goes_up,
    };
    if !is_right {
        return;
    }
    let span = cx.span(e);
    let receiver = cx.text_at(checked.receiver, Prec::Postfix, span);
    let text = format!(
        "{receiver}.saturating_{kind}({})",
        cx.text_in(checked.args[0], span)
    );
    let help = format!("consider using `saturating_{kind}`");
    cx.replace(
        MANUAL_SATURATING_ARITHMETIC,
        e,
        "manual saturating arithmetic",
        &help,
        text,
    );
}

fn nonzero(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    let Some(parent) = cx.parent(e).filter(|_| cx.wants(NEEDLESS_NONZERO_GET)) else {
        return;
    };
    let ty = cx.ty(e);
    let (operation, is_there) = match cx.kind(parent) {
        ExprKind::MethodCall {
            receiver, segment, ..
        } if *receiver == e => match segment.ident.as_str() {
            name @ ("leading_zeros" | "trailing_zeros") => (name, cx.msrv(1, 53)),
            name @ "is_power_of_two" => (name, cx.msrv(1, 59)),
            name @ ("ilog2" | "ilog10") => (name, cx.msrv(1, 67) && !ty.is_signed()),
            name @ ("is_positive" | "is_negative") => (name, cx.msrv(1, 71)),
            _ => return,
        },
        ExprKind::Binary(op @ (BinOpKind::Div | BinOpKind::Rem), _, right) if *right == e => (
            if *op == BinOpKind::Div { "/" } else { "%" },
            cx.msrv(1, 51) && !ty.is_signed() && !cx.in_const(e),
        ),
        ExprKind::AssignOp(op @ (BinOpKind::Div | BinOpKind::Rem), _, right) if *right == e => (
            if *op == BinOpKind::Div { "/=" } else { "%=" },
            cx.msrv(1, 79) && !ty.is_signed() && !cx.in_const(e),
        ),
        _ => return,
    };
    let receiver = cx.ty(m.receiver);
    if !is_there || cx.span(parent).from_expansion() || cx.span(e).from_expansion() {
        return;
    }
    // An operator has no way to go through the reference.
    if let ExprKind::Binary(_, left, _) | ExprKind::AssignOp(_, left, _) = cx.kind(parent)
        && (matches!(receiver.kind(), Kind::Ref(..)) || cx.ty(*left) != ty)
    {
        return;
    }
    let span = cx.tail_span(e, &m);
    let finding = Finding::new(
        NEEDLESS_NONZERO_GET,
        span,
        format!("unnecessary `get` before `{operation}`"),
    );
    cx.lint(
        e,
        finding.suggest("remove this", span, "", Applicability::Exact),
    );
}

/// `min(a, b)`, `a.max(b)`
fn bound(cx: &BodyCx<'_>, e: ExprId) -> Option<(bool, [ExprId; 2])> {
    if cx.span(e).from_expansion() {
        return None;
    }
    let args = match cx.kind(e) {
        ExprKind::Call(_, args) => match args.as_slice() {
            &[a, b] => [a, b],
            _ => return None,
        },
        ExprKind::MethodCall { receiver, args, .. } => match args.as_slice() {
            &[b] => [*receiver, b],
            _ => return None,
        },
        _ => return None,
    };
    let name = cx.std_call(e)?;
    let of = name.split("::").next()?;
    if !matches!(of, "Ord" | "cmp" | "f32" | "f64") {
        return None;
    }
    match name.rsplit("::").next()? {
        "min" => Some((false, args)),
        "max" => Some((true, args)),
        _ => None,
    }
}

/// How two constants compare.
fn compare(cx: &BodyCx<'_>, a: ExprId, b: ExprId, looks_up: bool) -> Option<Ordering> {
    let text = |e: ExprId| {
        cx.lit(e)
            .filter(|lit| lit.kind == LitKind::Str && !lit.symbol.as_str().contains('\\'))
            .map(|lit| lit.symbol.as_str())
    };
    if let (Some(a), Some(b)) = (text(a), text(b)) {
        return Some(a.cmp(b));
    }
    order(cx.constant(a)?, cx.constant(b)?)
        .filter(|_| looks_up || cx.value(a).is_some() && cx.value(b).is_some())
}

fn order(a: Value, b: Value) -> Option<Ordering> {
    match (a, b) {
        (Value::Int(a), Value::Int(b)) => Some(a.cmp(&b)),
        (Value::Big(a), Value::Big(b)) => Some(a.cmp(&b)),
        (Value::Big(_), Value::Int(_)) => Some(Ordering::Greater),
        (Value::Int(_), Value::Big(_)) => Some(Ordering::Less),
        (Value::Float(a), Value::Float(b)) => a.partial_cmp(&b),
        (Value::Char(a), Value::Char(b)) => Some(a.cmp(&b)),
        _ => None,
    }
}

fn bounds(cx: &BodyCx<'_>, e: ExprId) {
    let Some((is_max, [a, b])) = bound(cx, e) else {
        return;
    };
    let is_known = |e: ExprId| compare(cx, e, e, true).is_some();
    // Of the two, the constant and the rest.
    let split = |[a, b]: [ExprId; 2]| match (is_known(a), is_known(b)) {
        (true, false) => Some((a, b)),
        (false, true) => Some((b, a)),
        _ => None,
    };
    if let Some((outer, rest)) = split([a, b])
        && let Some((is_inner_max, inner)) = bound(cx, rest)
        && is_inner_max != is_max
        && let Some((inner, x)) = split(inner)
    {
        let is_written = compare(cx, outer, inner, false).is_some();
        match (is_max, compare(cx, outer, inner, true)) {
            (true, Some(Ordering::Greater | Ordering::Equal))
            | (false, Some(Ordering::Less | Ordering::Equal)) => {
                let message = "this `min`/`max` combination leads to constant result";
                if is_written {
                    cx.lint(e, Finding::new(MIN_MAX, cx.span(e), message));
                }
            }
            (_, Some(_)) => {
                let (min, max) = if is_max {
                    (outer, inner)
                } else {
                    (inner, outer)
                };
                clamp(cx, e, x, min, max);
            }
            _ => {}
        }
        return;
    }
    if !cx.wants(UNNECESSARY_MIN_OR_MAX)
        || !matches!(cx.kind(e), ExprKind::MethodCall { .. })
        || cx.int_range(cx.ty(e)).is_none()
    {
        return;
    }
    // One that's never what it is compared with, with the result there always is.
    let (never, result) = match compare(cx, a, b, true) {
        Some(order) => {
            let first = matches!(
                (is_max, order),
                (true, Ordering::Greater | Ordering::Equal)
                    | (false, Ordering::Less | Ordering::Equal)
            );
            if first { (b, a) } else { (a, b) }
        }
        None => {
            let extreme = |e: ExprId, of_max: bool| is_extreme(cx, e, of_max);
            if extreme(b, !is_max) {
                (b, a)
            } else if extreme(a, !is_max) {
                (a, b)
            } else if extreme(a, is_max) {
                (b, a)
            } else if extreme(b, is_max) {
                (a, b)
            } else {
                return;
            }
        }
    };
    let than = if is_max { "greater" } else { "smaller" };
    let (never, result) = (
        cx.text_in(never, cx.span(e)),
        cx.text_in(result, cx.span(e)),
    );
    let message = format!("`{never}` is never {than} than `{result}` and has therefore no effect");
    cx.replace(
        UNNECESSARY_MIN_OR_MAX,
        e,
        &message,
        "try",
        result.to_owned(),
    );
}

fn clamp(cx: &BodyCx<'_>, e: ExprId, x: ExprId, min: ExprId, max: ExprId) {
    if !cx.wants(MANUAL_CLAMP) || !cx.msrv(1, 50) || cx.in_const(e) {
        return;
    }
    // Panics if they're the wrong way around.
    if !matches!(
        compare(cx, min, max, true),
        Some(Ordering::Less | Ordering::Equal)
    ) || cx.ty(min) != cx.ty(max)
    {
        return;
    }
    let ty = cx.ty(x);
    if ty != cx.ty(min) || !(ty.is_float() || cx.implements(ty, "Ord")) {
        return;
    }
    let span = cx.span(e);
    let is_assigned = matches!(cx.kind(e), ExprKind::If { .. }) && cx.ty(e) == Type::UNIT;
    let mut text = format!(
        "{}.clamp({}, {})",
        cx.text_at(x, Prec::Postfix, span),
        cx.text_in(min, span),
        cx.text_in(max, span)
    );
    if is_assigned {
        text = format!("{} = {text};", cx.text_in(x, span));
    }
    let finding = Finding::new(
        MANUAL_CLAMP,
        span,
        "clamp-like pattern without using clamp function",
    );
    let note = match ty.is_float() {
        true => "clamp will panic if max < min, min.is_nan(), or max.is_nan()",
        false => "clamp will panic if max < min",
    };
    let finding = finding
        .suggest("replace with clamp", span, text, Applicability::Maybe)
        .note(note);
    cx.lint(
        e,
        if ty.is_float() {
            finding.note("clamp returns NaN if the input is NaN")
        } else {
            finding
        },
    );
}

/// `if x < 1 { 1 } else if x > 5 { 5 } else { x }`
fn if_clamp(cx: &BodyCx<'_>, e: ExprId, cond: ExprId, then: ExprId, els: ExprId) {
    if !cx.wants(MANUAL_CLAMP) || cx.span(e).from_expansion() {
        return;
    }
    let ExprKind::If {
        cond: second,
        then: other,
        els: last,
    } = cx.kind(cx.peel_blocks(els))
    else {
        return;
    };
    // What's compared, whether it's below, and with what.
    let test = |cond: ExprId| {
        let ExprKind::Binary(op, a, b) = cx.kind(cond) else {
            return None;
        };
        let is_less = match op {
            BinOpKind::Lt | BinOpKind::Le => true,
            BinOpKind::Gt | BinOpKind::Ge => false,
            _ => return None,
        };
        match (cx.constant(*a).is_some(), cx.constant(*b).is_some()) {
            (false, true) => Some((*a, is_less, *b)),
            (true, false) => Some((*b, !is_less, *a)),
            _ => None,
        }
    };
    let (Some((x, first_below, a)), Some((y, second_below, b))) = (test(cond), test(*second))
    else {
        return;
    };
    if first_below == second_below || !cx.same(x, y) {
        return;
    }
    let set = |branch: ExprId| match cx.kind(cx.peel_stmt_block(branch)) {
        ExprKind::Assign(place, value) => Some((*place, *value)),
        _ => None,
    };
    let is_right = match last {
        Some(last) => {
            cx.same(cx.peel_blocks(then), a)
                && cx.same(cx.peel_blocks(*other), b)
                && cx.same(cx.peel_blocks(*last), x)
        }
        None => match (set(then), set(*other)) {
            (Some((p, v)), Some((q, w))) => {
                cx.same(p, x) && cx.same(q, x) && cx.same(v, a) && cx.same(w, b)
            }
            _ => false,
        },
    };
    if is_right {
        let (min, max) = if first_below { (a, b) } else { (b, a) };
        clamp(cx, e, x, min, max);
    }
}

pub fn if_(cx: &BodyCx<'_>, e: ExprId, cond: ExprId, then: ExprId, els: Option<ExprId>) {
    match els {
        Some(els) => {
            abs_diff(cx, e, cond, then, els);
            if_clamp(cx, e, cond, then, els);
        }
        None => saturating_add(cx, e, cond, then),
    }
}

/// `if a > b { a - b } else { b - a }`
fn abs_diff(cx: &BodyCx<'_>, e: ExprId, cond: ExprId, then: ExprId, els: ExprId) {
    if !cx.wants(MANUAL_ABS_DIFF) || cx.span(e).from_expansion() {
        return;
    }
    let ExprKind::Binary(op, a, b) = cx.kind(cond) else {
        return;
    };
    let (large, small) = match op {
        BinOpKind::Gt | BinOpKind::Ge => (*a, *b),
        BinOpKind::Lt | BinOpKind::Le => (*b, *a),
        _ => return,
    };
    // Signed ones are cast to what `abs_diff` gives.
    let difference = |e: ExprId| {
        let e = cx.peel_blocks(e);
        match cx.kind(e) {
            ExprKind::Binary(BinOpKind::Sub, a, b) => Some((*a, *b, None)),
            ExprKind::Cast(inner, _) => match cx.kind(cx.peel_blocks(*inner)) {
                ExprKind::Binary(BinOpKind::Sub, a, b) => Some((*a, *b, Some(cx.ty(e)))),
                _ => None,
            },
            _ => None,
        }
    };
    let (Some((p, q, first)), Some((r, s, second))) = (difference(then), difference(els)) else {
        return;
    };
    let is_right = cx.same(p, large)
        && cx.same(q, small)
        && cx.same(r, small)
        && cx.same(s, large)
        && first == second;
    let ty = cx.peel_refs(cx.ty(*a));
    if !is_right || ty != cx.peel_refs(cx.ty(*b)) {
        return;
    }
    let is_there = match (ty.kind(), first) {
        (Kind::Uint(_), None) => cx.msrv(1, 60),
        (Kind::Int(_), Some(to)) => {
            cx.msrv(1, 60) && to.to_string() == ty.to_string().replace('i', "u")
        }
        _ => cx.is(ty, "Duration") && first.is_none() && cx.msrv(1, 81),
    };
    if !is_there {
        return;
    }
    let span = cx.span(e);
    let star = if matches!(cx.ty(small).kind(), Kind::Ref(..)) {
        "*"
    } else {
        ""
    };
    let text = format!(
        "{}.abs_diff({star}{})",
        cx.text_at(*a, Prec::Postfix, span),
        cx.text_in(*b, span)
    );
    cx.replace(
        MANUAL_ABS_DIFF,
        e,
        "manual absolute difference pattern without using `abs_diff`",
        "replace with `abs_diff`",
        text,
    );
}

/// `if x != u8::MAX { x += 1; }`
fn saturating_add(cx: &BodyCx<'_>, e: ExprId, cond: ExprId, then: ExprId) {
    if !cx.wants(IMPLICIT_SATURATING_ADD) || cx.span(e).from_expansion() || cx.in_const(e) {
        return;
    }
    let (ExprKind::Binary(op, a, b), ExprKind::AssignOp(BinOpKind::Add, place, one)) =
        (cx.kind(cond), cx.kind(cx.peel_stmt_block(then)))
    else {
        return;
    };
    let x = match op {
        BinOpKind::Ne if is_extreme(cx, *b, true) => *a,
        BinOpKind::Ne if is_extreme(cx, *a, true) => *b,
        BinOpKind::Lt if is_extreme(cx, *b, true) => *a,
        BinOpKind::Gt if is_extreme(cx, *a, true) => *b,
        _ => return,
    };
    if !cx.is_lit(*one, 1) || !cx.same(x, *place) || cx.peel_stmt_block(then) == then {
        return;
    }
    let is_else = cx.role(e) == crate::tree::Role::Else;
    let place = cx.text_in(*place, cx.span(e));
    let text = format!("{place} = {place}.saturating_add(1);");
    let text = if is_else {
        format!("{{{text} }}")
    } else {
        text
    };
    cx.replace(
        IMPLICIT_SATURATING_ADD,
        e,
        "manual saturating add detected",
        "use instead",
        text,
    );
}

pub fn binary(cx: &BodyCx<'_>, e: ExprId, op: BinOpKind, a: ExprId, b: ExprId) {
    if cx.span(e).from_expansion() {
        return;
    }
    use BinOpKind::*;
    match op {
        And | Or => {
            infinity(cx, e, op, a, b);
            if op == And {
                comparisons(cx, e, a, b);
            }
        }
        BitOr | Add => rotate(cx, e, a, b),
        Mul => size(cx, e, a, b),
        Div => subsec(cx, e, a, b),
        Sub => bit_width(cx, e, a, b),
        Lt => {
            overflow(cx, e, a, b);
            epsilon(cx, e, a, b);
        }
        Gt => {
            overflow(cx, e, b, a);
            epsilon(cx, e, b, a);
        }
        Eq | Ne => pointers(cx, e, op, a, b),
        _ => {}
    }
}

/// `x == f32::INFINITY || x == f32::NEG_INFINITY`
fn infinity(cx: &BodyCx<'_>, e: ExprId, op: BinOpKind, a: ExprId, b: ExprId) {
    let wanted = if op == BinOpKind::Or {
        BinOpKind::Eq
    } else {
        BinOpKind::Ne
    };
    let side = |e: ExprId| {
        let ExprKind::Binary(op, a, b) = cx.kind(e) else {
            return None;
        };
        if *op != wanted || !cx.ty(*a).is_float() {
            return None;
        }
        let infinite = |e: ExprId| match cx.constant(e) {
            Some(Value::Float(value)) if value.is_infinite() && cx.std_path(e).is_some() => {
                Some(value > 0.0)
            }
            _ => None,
        };
        match (cx.local(*a), cx.local(*b)) {
            (Some(local), None) => Some((local, *a, infinite(*b)?)),
            (None, Some(local)) => Some((local, *b, infinite(*a)?)),
            _ => None,
        }
    };
    let (Some((x, place, first)), Some((y, _, second))) = (side(a), side(b)) else {
        return;
    };
    if x != y || first == second || cx.in_const(e) && !cx.msrv(1, 83) {
        return;
    }
    let place = cx.text(place);
    if op == BinOpKind::Or {
        let text = format!("{place}.is_infinite()");
        cx.replace(
            MANUAL_IS_INFINITE,
            e,
            "manually checking if a float is infinite",
            "use the dedicated method instead",
            text,
        );
    } else {
        let span = cx.span(e);
        let finding = Finding::new(
            MANUAL_IS_FINITE,
            span,
            "manually checking if a float is finite",
        );
        let finding = finding
            .suggest(
                "use the dedicated method instead",
                span,
                format!("{place}.is_finite()"),
                Applicability::Maybe,
            )
            .suggest(
                "this will alter how it handles NaN; if that is a problem, use instead",
                span,
                format!("{place}.is_finite() || {place}.is_nan()"),
                Applicability::Maybe,
            )
            .suggest(
                "or, for conciseness",
                span,
                format!("!{place}.is_infinite()"),
                Applicability::Maybe,
            );
        cx.lint(e, finding);
    }
}

/// `x < 5 && x > 9`
fn comparisons(cx: &BodyCx<'_>, e: ExprId, a: ExprId, b: ExprId) {
    if !cx.wants(IMPOSSIBLE_COMPARISONS) && !cx.wants(REDUNDANT_COMPARISONS) {
        return;
    }
    let is_known = |e: ExprId| compare(cx, e, e, true).is_some();
    // What's compared, whether it has to be less, or can be equal, and with what.
    let side = |e: ExprId| {
        let ExprKind::Binary(op, a, b) = cx.kind(e) else {
            return None;
        };
        let (is_less, or_equal) = match op {
            BinOpKind::Lt => (true, false),
            BinOpKind::Le => (true, true),
            BinOpKind::Gt => (false, false),
            BinOpKind::Ge => (false, true),
            _ => return None,
        };
        match (is_known(*a), is_known(*b)) {
            (false, true) => Some((*a, is_less, or_equal, *b)),
            (true, false) => Some((*b, !is_less, or_equal, *a)),
            _ => None,
        }
    };
    let (Some((x, left_less, left_equal, l)), Some((y, right_less, right_equal, r))) =
        (side(a), side(b))
    else {
        return;
    };
    if cx.ty(l) != cx.ty(r) || !crate::same::Same::without_effects(cx).exprs(x, y) {
        return;
    }
    let Some(order) = compare(cx, l, r, true) else {
        return;
    };
    let span = cx.span(e);
    let text = |e: ExprId| cx.text_in(e, span);
    if left_less != right_less {
        let (hi, lo) = if left_less { (l, r) } else { (r, l) };
        let is_impossible = match (order, left_less) {
            (Ordering::Equal, _) => !(left_equal && right_equal),
            (Ordering::Less, true) | (Ordering::Greater, false) => true,
            _ => false,
        };
        if is_impossible {
            let finding = Finding::new(
                IMPOSSIBLE_COMPARISONS,
                span,
                "boolean expression will never evaluate to 'true'",
            );
            let note = match order {
                Ordering::Equal => format!(
                    "`{}` cannot simultaneously be greater than and less than `{}`",
                    text(x),
                    text(l)
                ),
                _ => format!(
                    "since `{}` < `{}`, the expression evaluates to false for any value of `{}`",
                    text(hi),
                    text(lo),
                    text(x)
                ),
            };
            cx.lint(e, finding.note(note));
        }
        return;
    }
    let left_wins = match (order, left_less) {
        (Ordering::Equal, _) if left_equal == right_equal => return,
        (Ordering::Equal, _) => right_equal,
        (Ordering::Less, true) | (Ordering::Greater, false) => true,
        _ => false,
    };
    let (useless, kept, side) = if left_wins {
        (b, a, "right")
    } else {
        (a, b, "left")
    };
    let finding = Finding::new(
        REDUNDANT_COMPARISONS,
        span,
        format!("{side}-hand side of `&&` operator has no effect"),
    );
    let note = format!(
        "if `{}` evaluates to true, `{}` will always evaluate to true as well",
        text(kept),
        text(useless)
    );
    cx.lint(e, finding.note(note));
}

/// `(x >> 8) | (x << 24)`
fn rotate(cx: &BodyCx<'_>, e: ExprId, a: ExprId, b: ExprId) {
    if !cx.wants(MANUAL_ROTATE) {
        return;
    }
    let ty = cx.ty(e);
    let (Kind::Int(_) | Kind::Uint(_)) = ty.kind() else {
        return;
    };
    let bits = i128::from(urc_ty::consteval::int_bits(ty, cx.tcx.pointer_width));
    let shift = |e: ExprId| match cx.kind(e) {
        ExprKind::Binary(op @ (BinOpKind::Shl | BinOpKind::Shr), x, by) => Some((*op, *x, *by)),
        _ => None,
    };
    let (Some((first, x, l)), Some((second, y, r))) = (shift(a), shift(b)) else {
        return;
    };
    if first == second
        || !crate::same::Same::without_effects(cx).exprs(x, y)
        || !cx.same_macros(x, y)
        || cx.ty(x) != ty
    {
        return;
    }
    let value = |e: ExprId| match cx.constant(e) {
        Some(Value::Int(value)) => Some(value),
        _ => None,
    };
    // `32 - n`, `31 ^ n`
    let completes = |whole: ExprId, part: ExprId| match cx.kind(whole) {
        ExprKind::Binary(BinOpKind::Sub, all, n) => value(*all) == Some(bits) && cx.same(*n, part),
        ExprKind::Binary(BinOpKind::BitXor, all, n) => {
            value(*all) == Some(bits - 1) && cx.same(*n, part)
        }
        _ => false,
    };
    let amount = match (value(l), value(r)) {
        (Some(n), Some(m)) if n + m == bits && n > 0 && m > 0 => l,
        (Some(_), Some(_)) => return,
        _ if completes(r, l) => l,
        _ if completes(l, r) => r,
        _ => return,
    };
    let op = if amount == l { first } else { second };
    let method = if op == BinOpKind::Shl {
        "rotate_left"
    } else {
        "rotate_right"
    };
    let span = cx.span(e);
    let text = format!(
        "{}.{method}({})",
        cx.text_at(x, Prec::Postfix, span),
        cx.text_in(amount, span)
    );
    let message = "there is no need to manually implement bit rotation";
    // The sign isn't rotated by the shifts.
    match ty.is_signed() {
        true => cx.replace_maybe(
            MANUAL_ROTATE,
            e,
            message,
            "this expression can be rewritten as",
            text,
        ),
        false => cx.replace(
            MANUAL_ROTATE,
            e,
            message,
            "this expression can be rewritten as",
            text,
        ),
    }
}

/// The `T` of `size_of::<T>()`, as it is written.
fn size_of<'a>(cx: &BodyCx<'a>, e: ExprId, is_bare: bool) -> Option<(Type, &'a Ty)> {
    if cx.std_call(e) != Some("mem::size_of") {
        return None;
    }
    let ExprKind::Call(f, _) = cx.kind(e) else {
        return None;
    };
    let ExprKind::Path(QPath::Resolved(_, path)) = cx.kind(*f) else {
        return None;
    };
    if is_bare && path.segments.len() > 1 {
        return None;
    }
    let args = path.segments.last()?.args.as_ref()?;
    let ty = args.args.iter().find_map(|arg| match arg {
        GenericArg::Type(ty) => Some(ty),
        _ => None,
    })?;
    Some((cx.tcx_ty(ty), ty))
}

/// `size_of::<u8>() * 8`, `v.len() * size_of::<u8>()`
fn size(cx: &BodyCx<'_>, e: ExprId, a: ExprId, b: ExprId) {
    let bits = |size: ExprId, eight: ExprId| {
        Some(size_of(cx, size, true)?).filter(|_| cx.is_lit(eight, 8))
    };
    if let Some((ty, written)) = bits(a, b).or_else(|| bits(b, a)) {
        if matches!(ty.kind(), Kind::Int(_) | Kind::Uint(_)) && cx.msrv(1, 53) {
            let mut text = format!("{}::BITS as usize", cx.snippet(written.span));
            let parent = cx.parent(e);
            let needs_parens = match parent.map(|p| cx.kind(p)) {
                Some(ExprKind::MethodCall { receiver, .. }) => *receiver == e,
                Some(ExprKind::AddrOf(..) | ExprKind::Unary(..)) => true,
                _ => false,
            };
            // It's cast to the type it has.
            if let Some(ExprKind::Cast(..)) = parent.map(|p| cx.kind(p)) {
                text = format!("({text})");
            }
            if needs_parens
                && !cx
                    .snippet(cx.span(e).with_lo(cx.span(e).lo.saturating_sub(1)))
                    .starts_with('(')
            {
                text = format!("({text})");
            }
            let message = "usage of `size_of::<T>()` to obtain the size of `T` in bits";
            cx.replace(MANUAL_BITS, e, message, "consider using", text);
        }
        return;
    }
    if !cx.wants(MANUAL_SLICE_SIZE_CALCULATION) || cx.in_const(e) && !cx.msrv(1, 85) {
        return;
    }
    let slice = |len: ExprId, size: ExprId| {
        if cx.span(len).from_expansion() || cx.span(size).from_expansion() {
            return None;
        }
        let (len, size) = (cx.initializer(len), cx.initializer(size));
        let m = cx
            .method(len)
            .filter(|_| matches!(cx.std_call(len), Some("slice::len")))?;
        let (of, _) = size_of(cx, size, false)?;
        let ty = cx.peel_refs(cx.ty(m.receiver));
        let item = match ty.kind() {
            Kind::Slice(item) | Kind::Array(item, _) => *item,
            _ => return None,
        };
        (item == of).then_some(m.receiver)
    };
    if let Some(of) = slice(a, b).or_else(|| slice(b, a)) {
        let span = cx.span(e);
        let ty = cx.ty(of);
        let text = match ty.kind() {
            Kind::Ref(to, _) if !matches!(to.kind(), Kind::Ref(..)) => {
                cx.text_in(of, span).to_owned()
            }
            _ => format!("&{}", cx.text_at(of, Prec::Prefix, span)),
        };
        let text = format!("{}::mem::size_of_val({text})", cx.std());
        cx.replace_maybe(
            MANUAL_SLICE_SIZE_CALCULATION,
            e,
            "manual slice size calculation",
            "try",
            text,
        );
    }
}

/// `duration.subsec_nanos() / 1_000`
fn subsec(cx: &BodyCx<'_>, e: ExprId, a: ExprId, b: ExprId) {
    let (Some(m), Some(Value::Int(by))) = (cx.method(a), cx.value(b)) else {
        return;
    };
    let better = match (cx.std_call(a), by) {
        (Some("Duration::subsec_micros"), 1_000) | (Some("Duration::subsec_nanos"), 1_000_000) => {
            "subsec_millis"
        }
        (Some("Duration::subsec_nanos"), 1_000) => "subsec_micros",
        _ => return,
    };
    let text = format!(
        "{}.{better}()",
        cx.text_at(m.receiver, Prec::Postfix, cx.span(e))
    );
    let message = format!("calling `{better}()` is more concise than this calculation");
    cx.replace(DURATION_SUBSEC, e, &message, "try", text);
}

/// `u32::BITS - x.leading_zeros()` of what isn't a `u32`
fn bit_width(cx: &BodyCx<'_>, e: ExprId, a: ExprId, b: ExprId) {
    if !cx.wants(MISMATCHED_BIT_WIDTH_TYPE) {
        return;
    }
    let Some(m) = cx
        .method(b)
        .filter(|m| m.name == "leading_zeros" && cx.std_call(b).is_some())
    else {
        return;
    };
    let ExprKind::Path(QPath::TypeRelative(ty, segment)) = cx.kind(a) else {
        return;
    };
    if segment.ident.as_str() != "BITS" {
        return;
    }
    // `NonZero<T>` is as wide as `T`.
    let of = |ty: Type| match ty.kind() {
        Kind::Adt(_, args) if cx.is(ty, "NonZero") => (args.ty(0), true),
        _ => (ty, false),
    };
    let (used, value) = (cx.tcx_ty(ty), cx.peel_refs(cx.ty(m.receiver)));
    let ((used_inner, _), (inner, is_nonzero)) = (of(used), of(value));
    if used == value || cx.int_range(inner).is_none() || cx.int_range(used_inner).is_none() {
        return;
    }
    let finding = Finding::new(
        MISMATCHED_BIT_WIDTH_TYPE,
        cx.span(e),
        "possible buggy implementation of `bit_width`",
    );
    let note = "in order to calculate the bit width, `T::BITS` should match the type of the value calling `.leading_zeros()`";
    let name = match is_nonzero {
        true => format!("NonZero::<{inner}>"),
        false => inner.to_string(),
    };
    let help = format!("if you meant to use `{name}::BITS`, use");
    cx.lint(
        e,
        finding.note(note).suggest(
            help,
            cx.span(a),
            format!("{name}::BITS"),
            Applicability::Maybe,
        ),
    );
}

/// `a + b < a`, `a < a - b`
fn overflow(cx: &BodyCx<'_>, e: ExprId, less: ExprId, more: ExprId) {
    if !cx.wants(PANICKING_OVERFLOW_CHECKS)
        || !matches!(cx.ty(less).kind(), Kind::Uint(_) | Kind::Int(_))
    {
        return;
    }
    let (of, value) = match (cx.kind(less), cx.kind(more)) {
        (ExprKind::Binary(BinOpKind::Add, a, b), _) => (vec![*a, *b], more),
        (_, ExprKind::Binary(BinOpKind::Sub, a, _)) => (vec![*a], less),
        _ => return,
    };
    let Some(local) = cx.path_res(value) else {
        return;
    };
    if of.iter().any(|&part| cx.path_res(part) == Some(local)) && cx.ty(less) == cx.ty(value) {
        let message = "you are trying to use classic C overflow conditions that will fail in Rust";
        cx.lint(
            e,
            Finding::new(PANICKING_OVERFLOW_CHECKS, cx.span(e), message),
        );
    }
}

/// `(a - b) < f32::EPSILON`
fn epsilon(cx: &BodyCx<'_>, e: ExprId, less: ExprId, more: ExprId) {
    let is_epsilon = cx
        .std_path(more)
        .is_some_and(|path| path.ends_with("::EPSILON"))
        && cx.ty(more).is_float();
    if let ExprKind::Binary(BinOpKind::Sub, ..) = cx.kind(less)
        && is_epsilon
    {
        let finding = Finding::new(
            FLOAT_EQUALITY_WITHOUT_ABS,
            cx.span(e),
            "float equality check without `.abs()`",
        );
        let text = format!("{}.abs()", cx.text_at(less, Prec::Postfix, cx.span(e)));
        cx.lint(
            e,
            finding.suggest("add `.abs()`", cx.span(less), text, Applicability::Maybe),
        );
    }
}

/// `a as *const _ == b as *const _`
fn pointers(cx: &BodyCx<'_>, e: ExprId, op: BinOpKind, a: ExprId, b: ExprId) {
    if !cx.wants(PTR_EQ) {
        return;
    }
    let as_usize = |e: ExprId| match cx.kind(e) {
        ExprKind::Cast(inner, _) if cx.ty(e) == Type::USIZE => Some(*inner),
        _ => None,
    };
    let as_pointer = |mut e: ExprId| {
        let mut is_cast = false;
        while let ExprKind::Cast(inner, _) = cx.kind(e)
            && matches!(cx.ty(e).kind(), Kind::RawPtr(..))
            && !cx.span(e).from_expansion()
        {
            e = *inner;
            is_cast = true;
        }
        (is_cast && matches!(cx.ty(e).kind(), Kind::Ref(..))).then_some(e)
    };
    let (left, right) = match (as_usize(a), as_usize(b)) {
        (Some(a), Some(b)) => (a, b),
        _ => (a, b),
    };
    let (Some(x), Some(y)) = (as_pointer(left), as_pointer(right)) else {
        return;
    };
    let item = |e: ExprId| match cx.ty(e).kind() {
        Kind::Ref(to, _) => Some(*to),
        _ => None,
    };
    if item(x) != item(y) {
        return;
    }
    let not = if op == BinOpKind::Ne { "!" } else { "" };
    let std = cx.std();
    let span = cx.span(e);
    let text = format!(
        "{not}{std}::ptr::eq({}, {})",
        cx.text_in(x, span),
        cx.text_in(y, span)
    );
    cx.replace(
        PTR_EQ,
        e,
        &format!("use `{std}::ptr::eq` when comparing raw pointers"),
        "try",
        text,
    );
}

/// `assert!(true)`
pub fn assertion(cx: &BodyCx<'_>, e: ExprId, cond: ExprId) {
    let name = match macro_name(cx, e) {
        Some(name @ ("assert" | "debug_assert")) => name,
        _ => return,
    };
    let ExprKind::Unary(UnOp::Not, cond) = cx.kind(cond) else {
        return;
    };
    let mut expn = cx.span(e).ctxt.outer_expn().data();
    if !cx.inputs.std_names.is_std_crate(expn.def_crate) {
        return;
    }
    while expn.call_site.from_expansion() {
        expn = expn.call_site.ctxt.outer_expn().data();
        if !cx.inputs.std_names.is_std_crate(expn.def_crate) {
            return;
        }
    }
    let name = match expn.name.as_str() {
        "debug_assert" => "debug_assert",
        _ => name,
    };
    let in_const = cx.in_const(e) && !matches!(cx.body.kind, BodyKind::Fn);
    let (message, help) = match (cx.value(*cond), cx.constant(*cond)) {
        (Some(Value::Bool(value)), _) => {
            if name == "debug_assert" && cx.bool_lit(*cond) == Some(false) {
                return;
            }
            match value {
                true => ("this assertion is always `true`", "remove the assertion"),
                false => (
                    "this assertion is always `false`",
                    "replace this with `panic!()` or `unreachable!()`",
                ),
            }
        }
        (None, Some(Value::Bool(_))) if !in_const => {
            let help = match (cx.msrv(1, 79), cx.msrv(1, 57)) {
                (true, _) => "consider moving this into a const block: `const { assert!(..) }`",
                (_, true) => {
                    "consider moving this to an anonymous constant: `const _: () = { assert!(..); }`"
                }
                _ => return,
            };
            ("this assertion has a constant value", help)
        }
        _ => return,
    };
    cx.lint(
        e,
        Finding::new(ASSERTIONS_ON_CONSTANTS, expn.call_site, message).help(help),
    );
}

/// `assert_eq!(x, true)`
pub fn asserted(
    cx: &BodyCx<'_>,
    e: ExprId,
    name: &str,
    a: ExprId,
    b: ExprId,
    call: urc_span::Span,
) {
    if !cx.wants(BOOL_ASSERT_COMPARISON) || call.from_expansion() {
        return;
    }
    let written = |e: ExprId| cx.bool_lit(e).filter(|_| !cx.span(e).from_expansion());
    let (value, other) = match (written(a), written(b)) {
        (Some(value), None) => (value, b),
        (None, Some(value)) => (value, a),
        _ => return,
    };
    if cx.ty(other) != Type::BOOL {
        return;
    }
    let is_eq = name.ends_with("_eq");
    let new = name.trim_end_matches("_eq").trim_end_matches("_ne");
    let not = if value == is_eq { "" } else { "!" };
    let text = cx.snippet(call);
    let mut finding = Finding::new(
        BOOL_ASSERT_COMPARISON,
        call,
        format!("used `{name}!` with a literal bool"),
    );
    if let Some(open) = text.find('!').map(|bang| bang + 2) {
        let inside = text.get(open..text.len() - 1).unwrap_or_default();
        let parts = crate::format::parts(inside);
        if let [first, second, ..] = parts.as_slice() {
            let at = if written(a).is_some() { second } else { first };
            let rest = &inside[second.1..];
            let kept = &inside[at.0..at.1];
            let kept = if not.is_empty() || cx.precedence(other) >= Prec::Prefix {
                kept.to_owned()
            } else {
                format!("({kept})")
            };
            let text = format!("{new}!({not}{kept}{rest})");
            finding = finding.suggest("replace it with", call, text, Applicability::Exact);
        }
    }
    cx.lint(e, finding);
}
