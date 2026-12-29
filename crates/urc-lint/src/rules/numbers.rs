//! Numbers that don't fit, and operations that fail. rustc's `types` and `known_panics_lint`.

use crate::consts::Value;
use crate::cx::BodyCx;
use crate::diag::{Applicability, Finding};
use crate::lint::*;
use urc_hir::*;
use urc_syntax::token::LitKind;
use urc_ty::consteval::int_bits;
use urc_ty::{Ty as Type, TyKind as Kind};

pub fn literal(cx: &BodyCx<'_>, e: ExprId, lit: &Lit) {
    if !cx.wants(OVERFLOWING_LITERALS) {
        return;
    }
    let ty = cx.ty(e);
    let text = lit.symbol.as_str();
    let is_negated = cx
        .parent(e)
        .is_some_and(|parent| matches!(cx.kind(parent), ExprKind::Unary(UnOp::Neg, _)));
    match lit.kind {
        LitKind::Integer if ty.is_integral() => {
            let (Some((_, max)), Some(value)) =
                (cx.int_range(ty), urc_ty::consteval::parse_int_lit(text))
            else {
                return;
            };
            let max = max + u128::from(ty.is_signed() && is_negated);
            if value <= max {
                return;
            }
            let whole = cx.parent(e).filter(|_| is_negated).unwrap_or(e);
            let shown = cx.snippet(cx.span(whole));
            let mut finding = Finding::new(
                OVERFLOWING_LITERALS,
                cx.span(whole),
                format!("literal out of range for `{ty}`"),
            );
            let bits = int_bits(ty, cx.tcx.pointer_width);
            finding = match (ty.is_signed(), is_bits(text)) {
                (true, true) if value <= u128::MAX >> (128 - bits) => {
                    let as_signed = (value << (128 - bits)) as i128 >> (128 - bits);
                    finding.note(format!(
                        "the literal `{shown}` (decimal `{value}`) does not fit into the type `{ty}` and will become `{as_signed}{ty}`"
                    ))
                }
                (true, _) => finding.note(format!(
                    "the literal `{shown}` does not fit into the type `{ty}` whose range is `{}..={}`",
                    -1 - (max.saturating_sub(u128::from(is_negated)) as i128),
                    max - u128::from(is_negated)
                )),
                (false, _) => finding.note(format!(
                    "the literal `{shown}` does not fit into the type `{ty}` whose range is `0..={max}`"
                )),
            };
            cx.lint(e, finding);
        }
        LitKind::Integer | LitKind::Float if ty.is_float() => {
            let digits = text.replace('_', "");
            let digits = digits.trim_end_matches("f32").trim_end_matches("f64");
            let is_infinite = match ty {
                Type::F32 => digits.parse::<f32>().is_ok_and(f32::is_infinite),
                Type::F64 => digits.parse::<f64>().is_ok_and(f64::is_infinite),
                _ => false,
            };
            if is_infinite {
                let finding = Finding::new(
                    OVERFLOWING_LITERALS,
                    cx.span(e),
                    format!("literal out of range for `{ty}`"),
                );
                let note = format!(
                    "the literal `{}` does not fit into the type `{ty}` and will be converted to `{ty}::INFINITY`",
                    cx.snippet(cx.span(e))
                );
                cx.lint(e, finding.note(note));
            }
        }
        _ => {}
    }
}

fn is_bits(text: &str) -> bool {
    text.starts_with("0x") || text.starts_with("0b")
}

/// What an operand is known to be, by itself or by the `let` it comes from.
fn known(cx: &BodyCx<'_>, e: ExprId) -> Option<Value> {
    // What's tested before may never be run.
    if let Some(local) = cx.local(e) {
        let is_tested = cx.around(e).any(|up| match cx.kind(up) {
            ExprKind::If { cond, .. } => cx.uses(*cond, local),
            ExprKind::Match { scrutinee, .. } => cx.uses(*scrutinee, local),
            _ => false,
        });
        if is_tested {
            return None;
        }
    }
    cx.constant(cx.initializer(e))
}

pub fn binary(cx: &BodyCx<'_>, e: ExprId, op: BinOpKind, a: ExprId, b: ExprId) {
    use BinOpKind::*;
    if cx.types.overloaded.contains_key(&e) {
        return;
    }
    match op {
        Add | Sub | Mul | Shl | Shr | Div | Rem => fails(cx, e, op, a, b),
        Eq | Ne | Lt | Le | Gt | Ge => {
            limits(cx, e, op, a, b);
            limits(cx, e, super::operators::mirror(op), b, a);
        }
        _ => {}
    }
}

pub fn fails(cx: &BodyCx<'_>, e: ExprId, op: BinOpKind, a: ExprId, b: ExprId) {
    use BinOpKind::*;
    let ty = cx.ty(a);
    if !ty.is_integral()
        || cx.in_const(e)
        || !(cx.wants(ARITHMETIC_OVERFLOW) || cx.wants(UNCONDITIONAL_PANIC))
    {
        return;
    }
    let (x, y) = (known(cx, a), known(cx, b));
    let bits = int_bits(ty, cx.tcx.pointer_width) as i128;
    let big = |value: Option<Value>| match value? {
        Value::Int(value) => Some((value, 0)),
        Value::Big(value) => Some((0, value)),
        _ => None,
    };
    let overflow = |label: String| {
        let finding = Finding::new(
            ARITHMETIC_OVERFLOW,
            cx.span(e),
            "this arithmetic operation will overflow",
        );
        cx.lint(e, finding.label(label));
    };
    let name = match op {
        Add => "add",
        Sub => "subtract",
        Mul => "multiply",
        Shl => "shift left",
        Shr => "shift right",
        Div => "divide",
        _ => "calculate the remainder of",
    };
    if matches!(op, Div | Rem) && y == Some(Value::Int(0)) {
        let what = if op == Div {
            "divide"
        } else {
            "calculate the remainder of"
        };
        let end = if op == Div {
            "by zero"
        } else {
            "with a divisor of zero"
        };
        let finding = Finding::new(
            UNCONDITIONAL_PANIC,
            cx.span(e),
            "this operation will panic at runtime",
        );
        cx.lint(
            e,
            finding.label(format!("attempt to {what} `{}` {end}", cx.text(a))),
        );
        return;
    }
    if matches!(op, Shl | Shr) {
        if let Some(Value::Int(by)) = y
            && !(0..bits).contains(&by)
        {
            overflow(format!("attempt to {name} by `{by}`, which would overflow"));
        }
        return;
    }
    let (Some((x, x_big)), Some((y, y_big)), Some((min, max))) = (big(x), big(y), cx.int_range(ty))
    else {
        return;
    };
    let fits = match (x_big, y_big) {
        (0, 0) => {
            let result = match op {
                Add => x.checked_add(y),
                Sub => x.checked_sub(y),
                Mul => x.checked_mul(y),
                Div | Rem => x.checked_div(y),
                _ => return,
            };
            match result {
                Some(result) => result >= min && (result < 0 || result as u128 <= max),
                None => bits == 128 && !ty.is_signed() && op != Sub,
            }
        }
        _ => return,
    };
    if !fits {
        overflow(format!(
            "attempt to compute `{}`, which would overflow",
            cx.snippet(cx.span(e))
        ));
    }
}

pub fn negated(cx: &BodyCx<'_>, e: ExprId, inner: ExprId) {
    let ty = cx.ty(e);
    if !ty.is_integral()
        || !ty.is_signed()
        || cx.types.overloaded.contains_key(&e)
        || !cx.wants(ARITHMETIC_OVERFLOW)
    {
        return;
    }
    let (Some(Value::Int(value)), Some((min, _))) = (known(cx, inner), cx.int_range(ty)) else {
        return;
    };
    if value == min && !cx.in_const(e) {
        let finding = Finding::new(
            ARITHMETIC_OVERFLOW,
            cx.span(e),
            "this arithmetic operation will overflow",
        );
        cx.lint(
            e,
            finding.label(format!(
                "attempt to negate `{ty}::MIN`, which would overflow"
            )),
        );
    }
}

pub fn index(cx: &BodyCx<'_>, e: ExprId, base: ExprId, at: ExprId) {
    if !cx.wants(UNCONDITIONAL_PANIC) || cx.types.overloaded.contains_key(&e) || cx.in_const(e) {
        return;
    }
    let Kind::Array(_, len) = *cx.peel_refs(cx.ty_adjusted(base)).kind() else {
        return;
    };
    let (Some(len), Some(Value::Int(at))) = (len.try_to_usize(), known(cx, at)) else {
        return;
    };
    if at >= len as i128 {
        let finding = Finding::new(
            UNCONDITIONAL_PANIC,
            cx.span(e),
            "this operation will panic at runtime",
        );
        cx.lint(
            e,
            finding.label(format!(
                "index out of bounds: the length is {len} but the index is {at}"
            )),
        );
    }
}

/// `x >= 0`
fn limits(cx: &BodyCx<'_>, e: ExprId, op: BinOpKind, a: ExprId, b: ExprId) {
    use BinOpKind::*;
    if !cx.wants(UNUSED_COMPARISONS) {
        return;
    }
    let ty = cx.ty(a);
    let ExprKind::Lit(lit) = cx.kind(b) else {
        return;
    };
    let (Some((min, max)), Some(value)) = (
        cx.int_range(ty),
        urc_ty::consteval::parse_int_lit(lit.symbol.as_str()),
    ) else {
        return;
    };
    if lit.kind != LitKind::Integer {
        return;
    }
    let (above, below) = (min < 0 || value > 0, value < max);
    let is_possible = match op {
        Lt | Ge => above && value <= max,
        Le | Gt => below,
        _ => value <= max,
    };
    if !is_possible {
        cx.lint(
            e,
            Finding::new(
                UNUSED_COMPARISONS,
                cx.span(e),
                "comparison is useless due to type limits",
            ),
        );
    }
}

/// `x == f32::NAN`
pub fn nan(cx: &BodyCx<'_>, e: ExprId, op: BinOpKind, a: ExprId, b: ExprId) {
    use BinOpKind::*;
    if !matches!(op, Eq | Ne | Lt | Le | Gt | Ge) || !cx.wants(INVALID_NAN_COMPARISONS) {
        return;
    }
    let is_nan = |e: ExprId| {
        let e = cx.peel_refs_of(e);
        let is_named = matches!(cx.kind(e), ExprKind::Path(_)) && cx.peel_refs(cx.ty(e)).is_float();
        is_named
            && (cx.path_def(e)).is_some_and(|def| {
                cx.hir.name(def).as_str() == "NAN" && cx.inputs.std_names.is_std(cx.tcx, def)
            })
    };
    let other = match (is_nan(a), is_nan(b)) {
        (true, _) => b,
        (_, true) => a,
        _ => return,
    };
    let span = cx.span(e);
    if !matches!(op, Eq | Ne) {
        let message = "incorrect NaN comparison, NaN is not orderable";
        return cx.lint(e, Finding::new(INVALID_NAN_COMPARISONS, span, message));
    }
    let message = "incorrect NaN comparison, NaN cannot be directly compared to itself";
    let mut finding = Finding::new(INVALID_NAN_COMPARISONS, span, message);
    if !span.from_expansion() {
        let start = if op == Ne { "!" } else { "" };
        let text = format!(
            "{start}{}.is_nan()",
            cx.text_at(cx.peel_refs_of(other), crate::cx::Prec::Postfix, span)
        );
        let help = "use `f32::is_nan()` or `f64::is_nan()` instead";
        finding = finding.suggest(help, span, text, Applicability::Exact);
    }
    cx.lint(e, finding);
}
