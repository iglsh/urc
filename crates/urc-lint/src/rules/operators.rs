//! Operators. After clippy's `operators`, `ranges`, `int_plus_one` and `neg_multiply`.

use crate::consts::Value;
use crate::cx::{BodyCx, Prec};
use crate::diag::{Applicability, Finding};
use crate::lint::*;
use crate::same::Same;
use crate::tree::SpanExt;
use urc_hir::*;
use urc_ty::{Ty as Type, TyKind as Kind};

pub fn binary(cx: &BodyCx<'_>, e: ExprId, op: BinOpKind, a: ExprId, b: ExprId) {
    use BinOpKind::*;
    if cx.span(e).from_expansion() {
        // Assertions compare for you.
        return;
    }
    let is_builtin = !cx.types.overloaded.contains_key(&e);
    eq_op(cx, e, op, a, b);
    if is_builtin {
        match op {
            Add | Sub | Mul | Div | Rem | BitAnd | BitOr | BitXor | Shl | Shr => {
                identity(cx, e, op, a, b);
                erasing(cx, e, op, a, b);
                arithmetic(cx, e, op, a, b);
            }
            _ => {}
        }
    }
    match op {
        Eq | Ne | Lt | Le | Gt | Ge => {
            super::methods::strings::chars_cmp(cx, e, op, a, b);
            super::methods::strings::chars_cmp(cx, e, op, b, a);
            bit_mask(cx, e, op, a, b);
            bit_mask(cx, e, mirror(op), b, a);
            extreme(cx, e, op, a, b);
            extreme(cx, e, mirror(op), b, a);
            cmp_owned(cx, e, op, a, b);
            cmp_owned(cx, e, op, b, a);
            to_none(cx, e, op, a, b);
            to_none(cx, e, op, b, a);
            plus_one(cx, e, op, a, b);
            float_cmp(cx, e, op, a, b);
            multiple_of(cx, e, op, a, b);
            cmp_null(cx, e, op, a, b);
        }
        And | Or => {
            double_comparison(cx, e, op, a, b);
            range_contains(cx, e, op, a, b);
        }
        _ => {}
    }
    op_ref(cx, e, op, a, b);
}

/// The operator that means the same with the operands swapped.
pub fn mirror(op: BinOpKind) -> BinOpKind {
    use BinOpKind::*;
    match op {
        Lt => Gt,
        Le => Ge,
        Gt => Lt,
        Ge => Le,
        op => op,
    }
}

fn eq_op(cx: &BodyCx<'_>, e: ExprId, op: BinOpKind, a: ExprId, b: ExprId) {
    use BinOpKind::*;
    let is_useless = matches!(
        op,
        Sub | Div | Eq | Ne | Lt | Le | Gt | Ge | And | Or | BitXor | BitAnd | BitOr
    );
    if !is_useless || !(cx.wants(EQ_OP) || cx.wants(ZERO_DIVIDED_BY_ZERO)) {
        return;
    }
    // Floats have NaN; macros may give the same by chance.
    let is_macro = cx.span(a).from_expansion() || cx.span(b).from_expansion();
    let is_zero = |e| matches!(cx.value(e), Some(Value::Float(v)) if v.to_bits() == 0);
    if op == Div && is_zero(a) && is_zero(b) {
        let name = if cx.ty(e) == Type::F32 { "f32" } else { "f64" };
        let finding = Finding::new(
            ZERO_DIVIDED_BY_ZERO,
            cx.span(e),
            "constant division of `0.0` with `0.0` will always result in NaN",
        );
        cx.lint(
            e,
            finding.help(format!(
                "consider using `{name}::NAN` if you would like a constant representing NaN"
            )),
        );
    }
    let has_macro = |e| crate::tree::any(cx.body, e, &mut |e| cx.span(e).from_expansion());
    let is_sum = matches!(cx.kind(a), ExprKind::Lit(_)) && matches!(cx.kind(b), ExprKind::Lit(_));
    let is_same_value = matches!(op, Eq | Ne | Lt | Le | Gt | Ge)
        && !is_sum
        && matches!((cx.value(a), cx.value(b)), (Some(Value::Int(a)), Some(Value::Int(b))) if a == b);
    let is_same = is_same_value || Same::without_effects(cx).exprs(a, b);
    if is_macro || !is_same || has_macro(a) || cx.is_test() {
        return;
    }
    let message = "equal expressions as operands to `".to_owned() + op.as_str() + "`";
    cx.lint(e, Finding::new(EQ_OP, cx.span(e), message));
}

fn identity(cx: &BodyCx<'_>, e: ExprId, op: BinOpKind, a: ExprId, b: ExprId) {
    use BinOpKind::*;
    if !cx.wants(IDENTITY_OP) {
        return;
    }
    let (x, y) = (cx.value(a), cx.value(b));
    let is_zero = |v: Option<Value>| v == Some(Value::Int(0));
    let is_one = |v: Option<Value>| v == Some(Value::Int(1));
    let is_ones = |v: Option<Value>, ty: Type| match v {
        Some(Value::Int(v)) if ty.is_signed() => v == -1,
        Some(Value::Int(v)) => cx.int_range(ty).is_some_and(|(_, max)| v as u128 == max),
        Some(Value::Big(v)) => cx.int_range(ty).is_some_and(|(_, max)| v == max),
        _ => false,
    };
    // `1 << 0` lines up with `1 << 1`; `0x00 | …` and `x * 1` with constants likewise.
    if op == Shl && is_zero(y) && is_one(x) {
        return;
    }
    let kept = match op {
        Add | BitOr | BitXor if is_zero(x) => b,
        Add | BitOr | BitXor | Sub | Shl | Shr if is_zero(y) => a,
        Mul if is_one(x) => b,
        Mul | Div if is_one(y) => a,
        BitAnd if is_ones(x, cx.ty(a)) => b,
        BitAnd if is_ones(y, cx.ty(b)) => a,
        // `2 % 3`
        Rem => match (x, y) {
            (Some(Value::Int(x)), Some(Value::Int(y))) if x.unsigned_abs() < y.unsigned_abs() => a,
            _ => return,
        },
        _ => return,
    };
    if cx.span(a).from_expansion() || cx.span(b).from_expansion() {
        return;
    }
    let span = cx.span(e);
    let is_ref = matches!(cx.ty(kept).kind(), Kind::Ref(..));
    let text = cx.text_in(kept, span);
    let around = cx
        .parent(e)
        .map_or(Prec::Jump, |parent| match cx.kind(parent) {
            ExprKind::Binary(op, ..) => Prec::of(*op),
            ExprKind::Unary(..) | ExprKind::Cast(..) => Prec::Prefix,
            ExprKind::MethodCall { .. } if cx.role(e) == crate::tree::Role::Receiver => {
                Prec::Postfix
            }
            _ => Prec::Jump,
        });
    let text = match (is_ref, cx.precedence(kept) < around) {
        (true, _) => format!("*{text}"),
        (false, true) => format!("({text})"),
        (false, false) => text.to_owned(),
    };
    let message = "this operation has no effect";
    cx.replace(IDENTITY_OP, e, message, "consider reducing it to", text);
}

fn erasing(cx: &BodyCx<'_>, e: ExprId, op: BinOpKind, a: ExprId, b: ExprId) {
    use BinOpKind::*;
    let is_zero = |e| cx.wants(ERASING_OP) && cx.value(e) == Some(Value::Int(0));
    let erased = match op {
        Mul | BitAnd => is_zero(a) || is_zero(b),
        Div => is_zero(a),
        _ => false,
    };
    if erased {
        let message =
            "this operation will always return zero. This is likely not the intended outcome";
        cx.lint(e, Finding::new(ERASING_OP, cx.span(e), message));
    }
}

fn arithmetic(cx: &BodyCx<'_>, e: ExprId, op: BinOpKind, a: ExprId, b: ExprId) {
    use BinOpKind::*;
    let span = cx.span(e);
    let ty = cx.peel_refs(cx.ty(a));
    if op == Rem && ty.is_integral() {
        match cx.constant(b) {
            Some(Value::Int(1)) => {
                cx.lint(
                    e,
                    Finding::new(MODULO_ONE, span, "any number modulo 1 will be 0"),
                );
            }
            Some(Value::Int(-1)) => {
                let message = "any number modulo -1 will panic/overflow or result in 0";
                cx.lint(e, Finding::new(MODULO_ONE, span, message));
            }
            _ => {}
        }
        rem_euclid(cx, e, a, b);
    }
    if matches!(op, Mul) && ty == cx.ty(e) {
        for (number, other) in [(a, b), (b, a)] {
            if cx.wants(NEG_MULTIPLY)
                && matches!(cx.kind(number), ExprKind::Unary(UnOp::Neg, one) if cx.lit(*one).is_some())
                && matches!(cx.value(number), Some(Value::Int(-1) | Value::Float(-1.0)))
                && !matches!(cx.value(other), Some(Value::Int(-1) | Value::Float(-1.0)))
                && (cx.ty(other).is_integral() || cx.ty(other).is_float())
            {
                let text = format!("-{}", cx.text_at(other, Prec::Prefix, span));
                let text = match cx.parent(e).map(|parent| cx.kind(parent)) {
                    Some(ExprKind::MethodCall { .. })
                        if cx.role(e) == crate::tree::Role::Receiver =>
                    {
                        format!("({text})")
                    }
                    _ => text,
                };
                cx.replace(
                    NEG_MULTIPLY,
                    e,
                    "this multiplication by -1 can be written more succinctly",
                    "consider using",
                    text,
                );
                break;
            }
        }
    }
    if matches!(op, Div) && ty.is_integral() && cx.value(e).is_none() && cx.wants(INTEGER_DIVISION)
    {
        let finding = Finding::new(INTEGER_DIVISION, span, "integer division");
        cx.lint(
            e,
            finding.help("division of integers may cause loss of precision. consider using floats"),
        );
    }
    if matches!(op, Div | Rem) && ty.is_integral() && cx.wants(INTEGER_DIVISION_REMAINDER_USED) {
        let finding = Finding::new(
            INTEGER_DIVISION_REMAINDER_USED,
            span,
            format!(
                "use of `{}` has been disallowed in this context",
                op.as_str()
            ),
        );
        cx.lint(e, finding);
    }
    if cx.ty(e).is_float()
        && matches!(op, Add | Sub | Mul | Div | Rem)
        && cx.wants(FLOAT_ARITHMETIC)
        && cx.constant(e).is_none()
        && !cx.in_const(e)
        // Once for all of a calculation.
        && !cx.around(e).any(|up| {
            cx.ty(up).is_float() && matches!(cx.kind(up), ExprKind::Binary(..)) || matches!(cx.kind(up), ExprKind::AssignOp(..))
        })
    {
        cx.lint(
            e,
            Finding::new(FLOAT_ARITHMETIC, span, "floating-point arithmetic detected"),
        );
    }
    div_ceil(cx, e, op, a, b);
    if matches!(op, BitAnd | BitOr) && cx.ty(e) == Type::BOOL && cx.wants(NEEDLESS_BITWISE_BOOL) {
        // The second operand runs either way.
        let calls = |e| matches!(cx.kind(e), ExprKind::Call(..) | ExprKind::MethodCall { .. });
        if !cx.is_pure(b) || crate::tree::any(cx.body, b, &mut |e| calls(e)) {
            return;
        }
        if matches!(cx.kind(b), ExprKind::Binary(..) | ExprKind::Unary(..)) {
            let lazy = if op == BitAnd { "&&" } else { "||" };
            let prec = if op == BitAnd { Prec::And } else { Prec::Or };
            let text = format!(
                "{} {lazy} {}",
                cx.text_at(a, prec, span),
                cx.text_at(b, prec, span)
            );
            let message = "use of bitwise operator instead of lazy operator between booleans";
            cx.replace(NEEDLESS_BITWISE_BOOL, e, message, "try", text);
        }
    }
}

/// `((a % b) + b) % b`
fn rem_euclid(cx: &BodyCx<'_>, e: ExprId, a: ExprId, b: ExprId) {
    if !cx.wants(MANUAL_REM_EUCLID) || !cx.msrv(1, 38) || cx.in_const(e) && !cx.msrv(1, 52) {
        return;
    }
    let ExprKind::Binary(BinOpKind::Add, x, y) = cx.kind(a) else {
        return;
    };
    let Some(Value::Int(divisor)) = cx.constant(b) else {
        return;
    };
    let is_divisor = |e| cx.constant(e) == Some(Value::Int(divisor));
    let inner = match (is_divisor(*x), is_divisor(*y)) {
        (true, _) => *y,
        (_, true) => *x,
        _ => return,
    };
    let ExprKind::Binary(BinOpKind::Rem, value, by) = cx.kind(inner) else {
        return;
    };
    // The type has to be known without the operators.
    if divisor <= 0
        || !is_divisor(*by)
        || !cx
            .local(*value)
            .is_some_and(|local| cx.is_local_certain(local))
    {
        return;
    }
    let text = format!(
        "{}.rem_euclid({divisor})",
        cx.text_at(*value, Prec::Postfix, cx.span(e))
    );
    cx.replace(
        MANUAL_REM_EUCLID,
        e,
        "manual `rem_euclid` implementation",
        "consider using",
        text,
    );
}

/// `(x + y - 1) / y`
fn div_ceil(cx: &BodyCx<'_>, e: ExprId, op: BinOpKind, a: ExprId, b: ExprId) {
    if op != BinOpKind::Div || !cx.wants(MANUAL_DIV_CEIL) || !cx.msrv(1, 73) {
        return;
    }
    // Of signed integers it isn't stable.
    if !matches!(cx.ty(a).kind(), Kind::Uint(_)) || !matches!(cx.ty(b).kind(), Kind::Uint(_)) {
        return;
    }
    use BinOpKind::{Add, Sub};
    let ExprKind::Binary(first, x, y) = cx.kind(a) else {
        return;
    };
    let less_one = |e: ExprId| match cx.kind(e) {
        ExprKind::Binary(Sub, y, one) => cx.is_lit(*one, 1) && cx.same(*y, b),
        _ => false,
    };
    let is_constant_less_one = |e: ExprId| match (cx.int_lit(e), cx.int_lit(b)) {
        (Some(e), Some(b)) => b > 1 && e == b - 1,
        _ => false,
    };
    let value = match first {
        Add if less_one(*y) || is_constant_less_one(*y) => *x,
        Add if less_one(*x) || is_constant_less_one(*x) => *y,
        Sub if cx.is_lit(*y, 1) => match cx.kind(*x) {
            ExprKind::Binary(Add, x, y) if cx.same(*y, b) => *x,
            ExprKind::Binary(Add, x, y) if cx.same(*x, b) => *y,
            _ => return,
        },
        _ => return,
    };
    if !cx.is_pure(value) || !cx.is_pure(b) {
        return;
    }
    let span = cx.span(e);
    let mut base = cx.text_at(value, Prec::Postfix, span);
    if let Some(lit) = cx.lit(value)
        && lit.suffix.as_str().is_empty()
    {
        base = format!("{base}_{}", urc_ty::print::ty_to_string(cx.ty(value)));
    }
    let text = format!("{base}.div_ceil({})", cx.text_in(b, span));
    cx.replace(
        MANUAL_DIV_CEIL,
        e,
        "manually reimplementing `div_ceil`",
        "consider using `.div_ceil()`",
        text,
    );
}

/// `x % 2 == 0`
fn multiple_of(cx: &BodyCx<'_>, e: ExprId, op: BinOpKind, a: ExprId, b: ExprId) {
    use BinOpKind::*;
    if !matches!(op, Eq | Ne | Gt) || !cx.wants(MANUAL_IS_MULTIPLE_OF) || !cx.msrv(1, 87) {
        return;
    }
    let rem = match (cx.is_lit(a, 0), cx.is_lit(b, 0)) {
        (false, true) => a,
        (true, false) if op != Gt => b,
        _ => return,
    };
    let ExprKind::Binary(Rem, x, y) = cx.kind(rem) else {
        return;
    };
    if !matches!(cx.ty(*x).kind(), Kind::Uint(_)) || cx.ty(*x) != cx.ty(*y) || !cx.is_certain(*x) {
        return;
    }
    if cx.in_const(e) && !cx.msrv(1, 90) || cx.span(rem).from_expansion() {
        return;
    }
    let span = cx.span(e);
    let not = if op == Eq { "" } else { "!" };
    let text = format!(
        "{not}{}.is_multiple_of({})",
        cx.text_at(*x, Prec::Postfix, span),
        cx.text_in(*y, span)
    );
    cx.replace(
        MANUAL_IS_MULTIPLE_OF,
        e,
        "manual implementation of `.is_multiple_of()`",
        "replace with",
        text,
    );
}

fn bit_mask(cx: &BodyCx<'_>, e: ExprId, op: BinOpKind, masked: ExprId, value: ExprId) {
    use BinOpKind::*;
    if !cx.wants(BAD_BIT_MASK) && !cx.wants(INEFFECTIVE_BIT_MASK) && !cx.wants(VERBOSE_BIT_MASK) {
        return;
    }
    let ExprKind::Binary(bit_op, x, y) = cx.kind(masked) else {
        return;
    };
    if !matches!(bit_op, BitAnd | BitOr | BitXor) || cx.types.overloaded.contains_key(&masked) {
        return;
    }
    let (Some(Value::Int(mask)), Some(Value::Int(value))) = (
        cx.constant(*x).or_else(|| cx.constant(*y)),
        cx.constant(value),
    ) else {
        return;
    };
    if mask < 0 || value < 0 {
        return;
    }
    let span = cx.span(e);
    let result = |lint, is: bool, note: String| {
        let message = format!("this comparison is always {is}");
        cx.lint(e, Finding::new(lint, span, message).note(note));
    };
    let ineffective = |which: &str| {
        let message = "this comparison's result is unaffected by the bitwise operation";
        let note =
            format!("the bits of `0x{mask:x}` are all in the trailing {which} of `0x{value:x}`");
        cx.lint(
            e,
            Finding::new(INEFFECTIVE_BIT_MASK, span, message).note(note),
        );
    };
    let bad = |is, what: &str| {
        result(
            BAD_BIT_MASK,
            is,
            format!("`0x{mask:x}` {what} the compared constant `0x{value:x}`"),
        );
    };
    let is_unsigned = !cx.ty(*x).is_signed();
    // `<=` is the opposite of `>`, and so on.
    let is_negated = matches!(op, Ne | Ge | Le);
    let trailing = |bits: u32| mask as u128 >> (bits % 128) == 0;
    match (op, bit_op) {
        (_, BitAnd) if mask == 0 => {
            let is = match op {
                Eq => value == 0,
                Ne => value != 0,
                Lt => 0 < value,
                Le => 0 <= value,
                Gt => 0 > value,
                _ => 0 >= value,
            };
            result(
                BAD_BIT_MASK,
                is,
                "`_ & 0` is always equal to zero".to_owned(),
            );
        }
        (Eq | Ne, BitAnd) if mask & value != value => {
            bad(is_negated, "is missing bits contained in")
        }
        (Eq | Ne, BitOr) if mask | value != value => bad(is_negated, "has bits not contained in"),
        (Lt | Ge, BitAnd) if is_unsigned && mask < value => bad(!is_negated, "is less than"),
        (Lt | Ge, BitOr) if is_unsigned && mask >= value => {
            bad(is_negated, "is greater than or equal to");
        }
        (Lt | Ge, BitXor) if is_unsigned && mask == 0 && value == 0 => {
            result(
                BAD_BIT_MASK,
                is_negated,
                "with constants resolved this is `_ ^ 0 < 0`".to_owned(),
            );
        }
        (Lt | Ge, BitOr | BitXor) if is_unsigned && trailing((value as u128).trailing_zeros()) => {
            ineffective("zeros");
        }
        (Le | Gt, BitAnd) if is_unsigned && mask <= value => {
            bad(!is_negated, "is less than or equal to");
        }
        (Le | Gt, BitOr) if is_unsigned && mask > value => bad(is_negated, "is greater than"),
        (Le | Gt, BitOr | BitXor) if is_unsigned && trailing((value as u128).trailing_ones()) => {
            ineffective("ones");
        }
        _ => {}
    }
    // `x & 15 == 0`
    if matches!(op, Eq | Ne)
        && *bit_op == BitAnd
        && value == 0
        && [*x, *y].iter().any(|&mask| cx.int_lit(mask).is_some())
        && (mask as u128 + 1).is_power_of_two()
        && mask > cx.inputs.conf.verbose_bit_mask_threshold as i128
    {
        let x = if cx.constant(*x).is_some() { *y } else { *x };
        let zeros = (mask + 1).trailing_zeros();
        let text = format!(
            "{}.trailing_zeros() {} {zeros}",
            cx.text_at(x, Prec::Postfix, span),
            if op == Eq { ">=" } else { "<" }
        );
        let message = "bit mask could be simplified with a call to `trailing_zeros`";
        cx.replace_maybe(VERBOSE_BIT_MASK, e, message, "try", text);
    }
}

/// `x < 0` with an unsigned `x`
fn extreme(cx: &BodyCx<'_>, e: ExprId, op: BinOpKind, a: ExprId, b: ExprId) {
    use BinOpKind::*;
    if !cx.wants(ABSURD_EXTREME_COMPARISONS) || cx.constant(a).is_some() {
        return;
    }
    let ty = cx.ty(a);
    let is_sized = |ty: Type| ty == Type::USIZE || ty == Type::ISIZE;
    let is_cast = |e: ExprId| matches!(cx.kind(e), ExprKind::Cast(inner, _) if is_sized(cx.ty(*inner)) != is_sized(cx.ty(e)));
    if ty != cx.ty(b) || is_cast(a) || is_cast(b) {
        return;
    }
    let value = match (cx.constant(b), ty) {
        (Some(Value::Bool(value)), Type::BOOL) => {
            if value {
                Some(1)
            } else {
                Some(-1)
            }
        }
        (Some(value), _) => cx.int_range(ty).and_then(|(min, max)| match value {
            Value::Int(value) if value == min => Some(-1),
            Value::Int(value) if value >= 0 && value as u128 == max => Some(1),
            Value::Big(value) if value == max => Some(1),
            _ => None,
        }),
        _ => None,
    };
    let Some(value) = value else { return };
    let (what, instead) = match (op, value) {
        (Lt, -1) => ("this comparison is always false", None),
        (Ge, -1) => ("this comparison is always true", None),
        (Le, -1) => (
            "the case where the two sides are not equal never occurs",
            Some("=="),
        ),
        (Gt, 1) => ("this comparison is always false", None),
        (Le, 1) => ("this comparison is always true", None),
        (Ge, 1) => (
            "the case where the two sides are not equal never occurs",
            Some("=="),
        ),
        _ => return,
    };
    let extreme = if value < 0 { "minimum" } else { "maximum" };
    let b_text = cx.text_in(b, cx.span(e));
    let conclusion = match instead {
        Some(op) => format!(
            "{what}, consider using `{} {op} {b_text}` instead",
            cx.text_in(a, cx.span(e))
        ),
        None => what.to_owned(),
    };
    let finding = Finding::new(
        ABSURD_EXTREME_COMPARISONS,
        cx.span(e),
        "this comparison involving the minimum or maximum element for this type contains a case that is always true or always false",
    );
    cx.lint(
        e,
        finding.help(format!(
            "because `{b_text}` is the {extreme} value for this type, {conclusion}"
        )),
    );
}

/// `x == "a".to_string()`
fn cmp_owned(cx: &BodyCx<'_>, e: ExprId, op: BinOpKind, other: ExprId, made: ExprId) {
    if !cx.wants(CMP_OWNED) || !matches!(op, BinOpKind::Eq | BinOpKind::Ne) {
        return;
    }
    let source = match cx.kind(made) {
        ExprKind::MethodCall { receiver, .. } => match cx.std_call(made) {
            Some("ToString::to_string" | "ToOwned::to_owned") => *receiver,
            _ => return,
        },
        ExprKind::Call(_, args) if args.len() == 1 => match cx.std_call(made) {
            Some("From::from") if cx.is(cx.ty(made), "String") => args[0],
            Some("ToString::to_string" | "ToOwned::to_owned") => args[0],
            _ => return,
        },
        _ => return,
    };
    if cx.span(source).from_expansion() || cx.span(made).from_expansion() {
        return;
    }
    let Some(eq) = cx.std_trait("PartialEq") else {
        return;
    };
    let source_ty = cx.ty(source);
    let other_ty = cx.ty(other);
    let borrowed = cx.peel_refs(source_ty);
    // Only what's known to be as good: text and what the operators take without a copy.
    let stars = if cx.holds(eq, other_ty, &[source_ty]) {
        ""
    } else if borrowed != source_ty && cx.holds(eq, other_ty, &[borrowed]) {
        "*"
    } else {
        return;
    };
    let span = cx.span(made);
    let text = format!("{stars}{}", cx.text_at(source, Prec::Prefix, span));
    let finding = Finding::new(
        CMP_OWNED,
        span,
        "this creates an owned instance just for comparison",
    );
    cx.lint(e, finding.suggest("try", span, text, Applicability::Exact));
}

fn to_none(cx: &BodyCx<'_>, e: ExprId, op: BinOpKind, a: ExprId, b: ExprId) {
    if !matches!(op, BinOpKind::Eq | BinOpKind::Ne) || !cx.wants(PARTIALEQ_TO_NONE) {
        return;
    }
    let is_none = |e: ExprId| {
        cx.is_none(cx.peel_blocks(cx.peel_refs_of(e)))
            && !cx.span(cx.peel_refs_of(e)).from_expansion()
    };
    if !is_none(b) || is_none(a) || !cx.is(cx.peel_refs(cx.ty(a)), "Option") {
        return;
    }
    let span = cx.span(e);
    let mut a = a;
    // `*x == None`
    while let ExprKind::Unary(UnOp::Deref, inner) | ExprKind::AddrOf(_, _, inner) = cx.kind(a) {
        a = *inner;
    }
    let method = if op == BinOpKind::Eq {
        "is_none"
    } else {
        "is_some"
    };
    let text = format!("{}.{method}()", cx.text_at(a, Prec::Postfix, span));
    let help = format!("use `Option::{method}()` instead");
    cx.replace(
        PARTIALEQ_TO_NONE,
        e,
        "binary comparison to literal `Option::None`",
        &help,
        text,
    );
}

/// `x >= y + 1`
fn plus_one(cx: &BodyCx<'_>, e: ExprId, op: BinOpKind, a: ExprId, b: ExprId) {
    use BinOpKind::*;
    if !cx.wants(INT_PLUS_ONE) || !cx.ty(a).is_integral() {
        return;
    }
    let add = |e: ExprId, wanted: BinOpKind| match cx.kind(e) {
        ExprKind::Binary(op, x, one) if *op == wanted && cx.is_lit(*one, 1) => Some(*x),
        ExprKind::Binary(Add, one, x) if wanted == Add && cx.is_lit(*one, 1) => Some(*x),
        _ => None,
    };
    let (a, op, b) = match op {
        Ge => match (add(b, Add), add(a, Sub)) {
            (Some(b), _) => (a, ">", b),
            (_, Some(a)) => (a, ">", b),
            _ => return,
        },
        Le => match (add(a, Add), add(b, Sub)) {
            (Some(a), _) => (a, "<", b),
            (_, Some(b)) => (a, "<", b),
            _ => return,
        },
        _ => return,
    };
    let span = cx.span(e);
    let text = format!(
        "{} {op} {}",
        cx.text_at(a, Prec::BitOr, span),
        cx.text_at(b, Prec::BitOr, span)
    );
    let message = "unnecessary `>= y + 1` or `x - 1 >=`";
    cx.replace(INT_PLUS_ONE, e, message, "change it to", text);
}

fn float_cmp(cx: &BodyCx<'_>, e: ExprId, op: BinOpKind, a: ExprId, b: ExprId) {
    if !matches!(op, BinOpKind::Eq | BinOpKind::Ne)
        || !cx.wants(FLOAT_CMP) && !cx.wants(FLOAT_CMP_CONST)
    {
        return;
    }
    let ty = cx.peel_refs(cx.ty(a));
    if !ty.is_float() || !cx.peel_refs(cx.ty(b)).is_float() {
        return;
    }
    // Zero and infinity are exact.
    let is_exact = |e: ExprId| {
        let mut e = cx.peel_refs_of(e);
        // An element of a constant array may be, too.
        while let ExprKind::Index(base, ..) = cx.kind(e) {
            e = *base;
            if cx.path_def(e).is_some() {
                return true;
            }
        }
        match cx.constant(e) {
            Some(Value::Float(value)) => value == 0.0 || value.is_infinite(),
            _ => match cx.path_def(e) {
                Some(def) => matches!(cx.hir.name(def).as_str(), "INFINITY" | "NEG_INFINITY"),
                None => false,
            },
        }
    };
    let is_sign = |e: ExprId| {
        let e = match cx.kind(e) {
            ExprKind::Unary(UnOp::Neg, inner) => *inner,
            _ => e,
        };
        cx.method(e).is_some_and(|m| m.name == "signum")
    };
    let is_comparison = std::iter::successors(Some(cx.def), |&def| cx.hir.parent(def)).any(|def| {
        let name = cx.hir.name(def).as_str();
        name == "eq" || name == "ne" || name.starts_with("eq_") || name.ends_with("_eq")
    });
    if is_exact(a) || is_exact(b) || is_sign(a) && is_sign(b) || is_comparison {
        return;
    }
    let is_const = |e: ExprId| {
        cx.constant(e).is_some()
            && crate::tree::any(cx.body, e, &mut |e| {
                matches!(cx.path_res(e), Some(Res::Def(DefKind::Const, _)))
            })
    };
    let lint = if is_const(a) || is_const(b) {
        FLOAT_CMP_CONST
    } else {
        FLOAT_CMP
    };
    cx.lint(
        e,
        Finding::new(lint, cx.span(e), "strict comparison of `f32` or `f64`"),
    );
}

fn cmp_null(cx: &BodyCx<'_>, e: ExprId, op: BinOpKind, a: ExprId, b: ExprId) {
    if !matches!(op, BinOpKind::Eq | BinOpKind::Ne) || !cx.wants(CMP_NULL) {
        return;
    }
    let is_null = |e: ExprId| {
        let e = match cx.kind(e) {
            ExprKind::Cast(inner, _) => *inner,
            _ => e,
        };
        matches!(cx.std_call(e), Some("ptr::null" | "ptr::null_mut"))
            || cx.is_lit(e, 0) && matches!(cx.ty(b).kind(), Kind::RawPtr(..))
    };
    let pointer = match (is_null(a), is_null(b)) {
        (true, false) => b,
        (false, true) => a,
        _ => return,
    };
    if !matches!(cx.ty(pointer).kind(), Kind::RawPtr(..)) || cx.in_const(e) && !cx.msrv(1, 84) {
        return;
    }
    let span = cx.span(e);
    let not = if op == BinOpKind::Ne { "!" } else { "" };
    let text = format!(
        "{not}{}.is_null()",
        cx.text_at(pointer, Prec::Postfix, span)
    );
    let message = "comparing with null is better expressed by the `.is_null()` method";
    cx.replace(CMP_NULL, e, message, "try", text);
}

/// `x == y || x < y`
fn double_comparison(cx: &BodyCx<'_>, e: ExprId, op: BinOpKind, a: ExprId, b: ExprId) {
    use BinOpKind::*;
    if !cx.wants(DOUBLE_COMPARISONS) {
        return;
    }
    let (ExprKind::Binary(f, x1, y1), ExprKind::Binary(g, x2, y2)) = (cx.kind(a), cx.kind(b))
    else {
        return;
    };
    if !cx.same(*x1, *x2) || !cx.same(*y1, *y2) || !cx.is_pure(*x1) || !cx.is_pure(*y1) {
        return;
    }
    let instead = match (op, *f, *g) {
        (Or, Eq, Lt) | (Or, Lt, Eq) => "<=",
        (Or, Eq, Gt) | (Or, Gt, Eq) => ">=",
        (Or, Lt, Gt) | (Or, Gt, Lt) if !cx.ty(*x1).is_float() => "!=",
        (And, Le, Ge) | (And, Ge, Le) => "==",
        _ => return,
    };
    let span = cx.span(e);
    let text = format!(
        "{} {instead} {}",
        cx.text_at(*x1, Prec::BitOr, span),
        cx.text_at(*y1, Prec::BitOr, span)
    );
    cx.replace(
        DOUBLE_COMPARISONS,
        e,
        "this binary expression can be simplified",
        "try",
        text,
    );
}

/// `x >= 3 && x < 8`
fn range_contains(cx: &BodyCx<'_>, e: ExprId, op: BinOpKind, a: ExprId, b: ExprId) {
    if !cx.wants(MANUAL_RANGE_CONTAINS) || !cx.msrv(1, 35) || cx.in_const(e) {
        return;
    }
    if range_of(cx, e, op, a, b) {
        return;
    }
    // `a && x >= 3 && x < 8` is `(a && x >= 3) && x < 8`.
    if let ExprKind::Binary(inner, _, middle) = cx.kind(a)
        && *inner == op
    {
        range_of(cx, e, op, *middle, b);
    }
}

fn range_of(cx: &BodyCx<'_>, e: ExprId, op: BinOpKind, a: ExprId, b: ExprId) -> bool {
    use BinOpKind::*;
    // (value, operator, bound), with the constant bound on the right.
    let bound = |e: ExprId| {
        let ExprKind::Binary(op, x, y) = cx.kind(e) else {
            return None;
        };
        if !matches!(op, Lt | Le | Gt | Ge) || cx.span(e).from_expansion() {
            return None;
        }
        match (cx.constant(*x), cx.constant(*y)) {
            (None, Some(value)) => Some((*x, *op, *y, value)),
            (Some(value), None) => Some((*y, mirror(*op), *x, value)),
            _ => None,
        }
    };
    let (Some(first), Some(second)) = (bound(a), bound(b)) else {
        return false;
    };
    let (Some(local), Some(other)) = (cx.local(first.0), cx.local(second.0)) else {
        return false;
    };
    if local != other || cx.is_adjusted(first.0) {
        return false;
    }
    let is_lower = |op| match op {
        Gt | Ge => (true, op == Ge),
        _ => (false, op == Le),
    };
    let ((first_lower, first_incl), (second_lower, second_incl)) =
        (is_lower(first.1), is_lower(second.1));
    if first_lower == second_lower {
        return false;
    }
    let (low, low_incl, high, high_incl) = match first_lower {
        true => (first, first_incl, second, second_incl),
        false => (second, second_incl, first, first_incl),
    };
    // `x < 3 || x > 8` is outside of `3..=8`.
    let (low, low_incl, high, high_incl) = match op {
        And => (low, low_incl, high, high_incl),
        _ => (high, !high_incl, low, !low_incl),
    };
    if !low_incl {
        return false;
    }
    let is_ordered = match (low.3, high.3) {
        (Value::Int(a), Value::Int(b)) => a < b,
        (Value::Char(a), Value::Char(b)) => a < b,
        // With NaN the negation would mean something else.
        (Value::Float(a), Value::Float(b)) => a < b && op == And,
        _ => false,
    };
    if !is_ordered {
        return false;
    }
    let whole = cx.span(e);
    let span = match cx.kind(e) {
        ExprKind::Binary(_, left, _) if *left == a => whole,
        _ => whole.with_lo(cx.span(a).lo),
    };
    let written = cx.snippet(span);
    if written.matches('(').count() != written.matches(')').count() {
        return false;
    }
    let dots = if high_incl { "..=" } else { ".." };
    let not = if op == Or { "!" } else { "" };
    let name = cx.body.local(local).name.as_str();
    let low_text = cx.text_in(low.2, span);
    // `1.0..2.0` is read well; `1.` isn't.
    let space = if low_text.ends_with('.') { " " } else { "" };
    let text = format!(
        "{not}({low_text}{space}{dots}{}).contains(&{name})",
        cx.text_in(high.2, span)
    );
    let what = if high_incl { "RangeInclusive" } else { "Range" };
    let finding = Finding::new(
        MANUAL_RANGE_CONTAINS,
        span,
        format!(
            "manual `{}{what}::contains` implementation",
            if op == Or { "!" } else { "" }
        ),
    );
    cx.lint(e, finding.suggest("use", span, text, Applicability::Exact));
    true
}

/// `&x == &y`
fn op_ref(cx: &BodyCx<'_>, e: ExprId, op: BinOpKind, a: ExprId, b: ExprId) {
    use BinOpKind::*;
    if !cx.wants(OP_REF) || matches!(op, And | Or) || cx.lit(cx.peel_refs_of(a)).is_some() {
        return;
    }
    let trait_ = match op {
        Add => "Add",
        Sub => "Sub",
        Mul => "Mul",
        Div => "Div",
        Rem => "Rem",
        BitXor => "BitXor",
        BitAnd => "BitAnd",
        BitOr => "BitOr",
        Shl => "Shl",
        Shr => "Shr",
        Eq | Ne => "PartialEq",
        _ => "PartialOrd",
    };
    let Some(trait_) = cx.std_trait(trait_) else {
        return;
    };
    let refs = |e: ExprId| match cx.kind(e) {
        ExprKind::AddrOf(BorrowKind::Ref, Mutability::Not, inner)
            if !cx.span(e).from_expansion() =>
        {
            Some(*inner)
        }
        _ => None,
    };
    // In the impl of the operator for the type, it's what makes it use the other impl.
    if let Some(parent) = cx.hir.parent(cx.def)
        && let Some(own) = cx.tcx.impl_trait_ref(parent)
        && own.def == trait_
    {
        return;
    }
    let is_unsized = |ty: Type| {
        matches!(
            ty.kind(),
            Kind::Str | Kind::Slice(_) | Kind::Dynamic(..) | Kind::Param(..)
        )
    };
    match (refs(a), refs(b)) {
        (Some(x), Some(y)) => {
            let (tx, ty) = (cx.ty(x), cx.ty(y));
            if !cx.holds(trait_, tx, &[ty]) {
                return;
            }
            let is_comparison = op.is_comparison();
            // Without the references, arithmetic takes the operands by value.
            if !is_comparison && !(cx.is_copy(tx) && cx.is_copy(ty))
                || is_unsized(tx) != is_unsized(ty)
            {
                return;
            }
            let edits = vec![
                (cx.span(a), cx.text_in(x, cx.span(e)).to_owned()),
                (cx.span(b), cx.text_in(y, cx.span(e)).to_owned()),
            ];
            let message = "needlessly taken reference of both operands";
            let finding = Finding::new(OP_REF, cx.span(e), message);
            cx.lint(
                e,
                finding.suggest_all("use the values directly", edits, Applicability::Exact),
            );
        }
        (Some(x), None) => {
            let tx = cx.ty(x);
            if cx.is_copy(tx) && !cx.span(x).from_expansion() && cx.holds(trait_, tx, &[cx.ty(b)]) {
                one_ref(cx, e, a, x, "left");
            }
        }
        (None, Some(y)) => {
            let ty = cx.ty(y);
            if cx.is_copy(ty) && cx.holds(trait_, cx.ty(a), &[ty]) {
                one_ref(cx, e, b, y, "right");
            }
        }
        _ => {}
    }
}

fn one_ref(cx: &BodyCx<'_>, e: ExprId, whole: ExprId, inner: ExprId, side: &str) {
    let message = format!("needlessly taken reference of {side} operand");
    let finding = Finding::new(OP_REF, cx.span(e), message);
    let text = cx.text_in(inner, cx.span(e));
    let help = format!("use the {side} value directly");
    cx.lint(
        e,
        finding.suggest(help, cx.span(whole), text, Applicability::Exact),
    );
}

fn is_partial(cx: &BodyCx<'_>, ty: Type) -> bool {
    !cx.implements(ty, "Ord")
        && cx
            .std_trait("PartialOrd")
            .is_some_and(|partial| cx.holds(partial, ty, &[ty]))
}

/// `assert_eq!(a, a)`, by the `match` that it is.
pub fn assertion(cx: &BodyCx<'_>, e: ExprId, scrutinee: ExprId) {
    let span = cx.span(e);
    if !span.from_expansion()
        || !(cx.wants(EQ_OP) || cx.wants(UNIT_CMP) || cx.wants(BOOL_ASSERT_COMPARISON))
    {
        return;
    }
    let expn = span.ctxt.outer_expn().data();
    let name = expn.name.as_str();
    if !matches!(name, "assert_eq" | "assert_ne") || expn.def_crate == cx.inputs.krate.0 {
        return;
    }
    let ExprKind::Tuple(parts) = cx.kind(scrutinee) else {
        return;
    };
    let [a, b] = parts.as_slice() else { return };
    let (ExprKind::AddrOf(_, _, a), ExprKind::AddrOf(_, _, b)) = (cx.kind(*a), cx.kind(*b)) else {
        return;
    };
    let mut outer = expn.clone();
    let mut name = name.to_owned();
    // `debug_assert_eq` is made of the other.
    if outer.call_site.from_expansion() {
        outer = outer.call_site.ctxt.outer_expn().data();
        name = outer.name.as_str().to_owned();
    }
    super::arithmetic::asserted(cx, e, &name, *a, *b, outer.call_site);
    super::units::asserted(cx, e, &name, *a, *b, outer.call_site);
    let is_plain = |e| !crate::tree::any(cx.body, e, &mut |e| cx.span(e).from_expansion());
    if !is_plain(*a) || !Same::without_effects(cx).exprs(*a, *b) || cx.is_test() {
        return;
    }
    let span = cx.span(*a).to(cx.span(*b));
    let message = format!("identical args used in this `{name}!` macro call");
    cx.lint(e, Finding::new(EQ_OP, span, message));
}

pub fn unary(cx: &BodyCx<'_>, e: ExprId, op: UnOp, inner: ExprId) {
    if op != UnOp::Not || cx.span(e).from_expansion() {
        return;
    }
    // `!(a < b)` of what's only partially ordered.
    if let ExprKind::Binary(cmp, a, _) = cx.kind(inner)
        && matches!(
            cmp,
            BinOpKind::Lt | BinOpKind::Le | BinOpKind::Gt | BinOpKind::Ge
        )
        && cx.wants(NEG_CMP_OP_ON_PARTIAL_ORD)
        && is_partial(cx, cx.peel_refs(cx.ty(*a)))
    {
        let message = "the use of negated comparison operators on partially ordered types produces code that is hard to read and refactor, please consider using the `partial_cmp` method instead, to make it clear that the two values could be incomparable";
        cx.lint(
            e,
            Finding::new(NEG_CMP_OP_ON_PARTIAL_ORD, cx.span(e), message),
        );
    }
}

pub fn assign(cx: &BodyCx<'_>, e: ExprId, place: ExprId, value: ExprId) {
    if cx.span(e).from_expansion() {
        return;
    }
    if cx.wants(SELF_ASSIGNMENT) && Same::without_effects(cx).exprs(place, value) {
        let (a, b) = (cx.text_in(place, cx.span(e)), cx.text_in(value, cx.span(e)));
        let message = format!("self-assignment of `{b}` to `{a}`");
        cx.lint(e, Finding::new(SELF_ASSIGNMENT, cx.span(e), message));
        return;
    }
    let ExprKind::Binary(op, a, b) = cx.kind(value) else {
        return;
    };
    use BinOpKind::*;
    if !matches!(
        op,
        Add | Sub | Mul | Div | Rem | BitAnd | BitOr | BitXor | Shl | Shr
    ) || !cx.wants(ASSIGN_OP_PATTERN)
        || cx.span(value).from_expansion()
    {
        return;
    }
    let same = Same::without_effects(cx);
    let mut uses = 0;
    crate::tree::any(cx.body, value, &mut |e| {
        uses += same.exprs(place, e) as u32;
        false
    });
    if uses != 1 {
        return;
    }
    let is_commutative = matches!(op, Add | Mul | BitAnd | BitOr | BitXor)
        && !cx.types.overloaded.contains_key(&value);
    let other = if same.exprs(place, *a) {
        *b
    } else if is_commutative && same.exprs(place, *b) {
        *a
    } else {
        return;
    };
    if cx.types.overloaded.contains_key(&value) {
        let trait_ = match op {
            Add => "AddAssign",
            Sub => "SubAssign",
            Mul => "MulAssign",
            Div => "DivAssign",
            Rem => "RemAssign",
            BitAnd => "BitAndAssign",
            BitOr => "BitOrAssign",
            BitXor => "BitXorAssign",
            Shl => "ShlAssign",
            _ => "ShrAssign",
        };
        let Some(trait_) = cx.std_trait(trait_) else {
            return;
        };
        if !cx.holds(trait_, cx.ty(place), &[cx.ty(other)]) {
            return;
        }
        // In the operator's own impl it would call itself.
        let own = cx
            .hir
            .parent(cx.def)
            .and_then(|parent| cx.tcx.impl_trait_ref(parent));
        if own.is_some_and(|own| own.def == trait_) {
            return;
        }
        // `x = x + &x[1..]` borrows what it would change.
        let mut shares = cx.in_const(e);
        crate::tree::any(cx.body, place, &mut |e| {
            shares |= cx.local(e).is_some_and(|local| cx.uses(other, local));
            shares
        });
        if shares {
            return;
        }
    } else if cx.in_const(e) && !cx.msrv(1, 57) {
        return;
    }
    let span = cx.span(e);
    let text = format!(
        "{} {}= {}",
        cx.text_in(place, span),
        op.as_str(),
        cx.text_in(other, span)
    );
    cx.replace(
        ASSIGN_OP_PATTERN,
        e,
        "manual implementation of an assign operation",
        "replace it with",
        text,
    );
}

/// `a -= a - b`
pub fn assign_op(cx: &BodyCx<'_>, e: ExprId, op: BinOpKind, place: ExprId, value: ExprId) {
    use BinOpKind::*;
    let span = cx.span(e);
    if span.from_expansion() {
        return;
    }
    if let ExprKind::Binary(inner, a, b) = cx.kind(value)
        && *inner == op
        && cx.wants(MISREFACTORED_ASSIGN_OP)
    {
        let same = Same::without_effects(cx);
        let is_commutative = matches!(op, Add | Mul | BitAnd | BitOr | BitXor);
        let other = if same.exprs(place, *a) {
            Some(*b)
        } else if is_commutative && same.exprs(place, *b) {
            Some(*a)
        } else {
            None
        };
        if let Some(other) = other {
            let (a, r, op) = (
                cx.text_in(place, span),
                cx.text_in(other, span),
                op.as_str(),
            );
            let finding = Finding::new(
                MISREFACTORED_ASSIGN_OP,
                span,
                "variable appears on both sides of an assignment operation",
            );
            let finding = finding
                .suggest(
                    format!("did you mean `{a} = {a} {op} {r}` or `{a} = {a} {op} {}`? Consider replacing it with", cx.text_in(value, span)),
                    span,
                    format!("{a} {op}= {r}"),
                    Applicability::Maybe,
                );
            cx.lint(e, finding);
        }
    }
    if !cx.types.overloaded.contains_key(&e) {
        if cx.ty(place).is_float()
            && cx.wants(FLOAT_ARITHMETIC)
            && matches!(op, Add | Sub | Mul | Div | Rem)
        {
            cx.lint(
                e,
                Finding::new(FLOAT_ARITHMETIC, span, "floating-point arithmetic detected"),
            );
        }
        if op == Rem && cx.ty(place).is_integral() && cx.constant(value) == Some(Value::Int(1)) {
            cx.lint(
                e,
                Finding::new(MODULO_ONE, span, "any number modulo 1 will be 0"),
            );
        }
    }
}
