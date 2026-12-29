//! `as`. After clippy's `casts` and `legacy_numeric_constants`.

use crate::consts::Value;
use crate::cx::{BodyCx, Prec};
use crate::diag::{Applicability, Finding};
use crate::early::EarlyCx;
use crate::lint::*;
use crate::tree::{self, Role};
use urc_hir::*;
use urc_syntax::ast;
use urc_syntax::token::LitKind;
use urc_ty::print::ty_to_string;
use urc_ty::typeck::Adjust;
use urc_ty::{Ty as Type, TyKind as Kind};

const INTS: [&str; 12] = [
    "i8", "i16", "i32", "i64", "i128", "isize", "u8", "u16", "u32", "u64", "u128", "usize",
];

pub fn check(cx: &BodyCx<'_>, e: ExprId, inner: ExprId, to_ty: &Ty) {
    let (from, to) = (cx.ty(inner), cx.ty(e));
    if from.has_errors() || to.has_errors() || from.has_infer() || to.has_infer() {
        return;
    }
    if hangs_on_cfg(cx, to_ty) {
        return;
    }
    let span = cx.span(e);
    if span.from_expansion() && !cx.text(e).contains(" as ") {
        // A procedural macro put it together.
        return;
    }
    if cx.wants(AS_CONVERSIONS) && !(span.from_expansion() && cx.snippet(span).contains('$')) {
        let finding = Finding::new(
            AS_CONVERSIONS,
            span,
            "using a potentially dangerous silent `as` conversion",
        );
        cx.lint(
            e,
            finding.help("consider using a safe wrapper for this conversion"),
        );
    }
    if unnecessary(cx, e, inner, to_ty, from, to) {
        return;
    }
    char_literal(cx, e, inner, to);
    if let Kind::RawPtr(pointee, mutability) = *to.kind() {
        to_pointer(cx, e, inner, to_ty, from, (to, pointee, mutability));
    }
    if to.is_numeric() {
        method_name(cx, e, inner, from, to);
        if from.is_numeric() {
            truncation(cx, e, inner, to_ty, from, to);
            wrap(cx, e, inner, from, to);
            precision(cx, e, from, to);
            sign(cx, e, inner, from, to);
            abs(cx, e, inner, from, to);
            if from.is_float()
                && to.is_integral()
                && matches!(cx.constant(inner), Some(Value::Float(v)) if v.is_nan())
            {
                let finding = Finding::new(
                    CAST_NAN_TO_INT,
                    span,
                    format!("casting a known NaN to {to}"),
                );
                cx.lint(e, finding.note("this always evaluates to 0"));
            }
        }
        lossless(cx, e, inner, to_ty, from, to);
        variant(cx, e, inner, from, to);
        function(cx, e, inner, from, to);
    }
    underscore(cx, e, to_ty, to);
}

/// The name that a type goes by when it's written as a primitive.
fn is_primitive(ty: &Ty) -> bool {
    matches!(&ty.kind, TyKind::Path(QPath::Resolved(_, path)) if matches!(path.res, Res::PrimTy(_)))
}

fn is_alias(ty: &Ty) -> bool {
    matches!(&ty.kind, TyKind::Path(QPath::Resolved(_, path)) if matches!(path.res, Res::Def(DefKind::TyAlias, _)))
        || matches!(&ty.kind, TyKind::Path(QPath::TypeRelative(..)))
        || matches!(&ty.kind, TyKind::Path(QPath::Resolved(Some(_), _)))
}

/// Whether it's one of several, for which the crate is configured.
fn hangs_on_cfg(cx: &BodyCx<'_>, ty: &Ty) -> bool {
    let TyKind::Path(QPath::Resolved(_, path)) = &ty.kind else {
        return false;
    };
    let Res::Def(_, def) = path.res else {
        return false;
    };
    cx.inputs.attributes_of(def).iter().any(|a| {
        a.name()
            .is_some_and(|name| matches!(name.as_str(), "cfg" | "cfg_attr"))
    })
}

/// Whether the type of something is that of an alias, which may be another one elsewhere.
fn hangs_on_alias(cx: &BodyCx<'_>, e: ExprId) -> bool {
    tree::any_here(cx.body, e, &mut |e| match cx.kind(e) {
        ExprKind::Path(_) => match cx.path_res(e) {
            Some(Res::Local(local)) => {
                let pat = cx.body.local(LocalId(local)).pat;
                let Some((init, ty)) = cx.let_with(pat) else {
                    return false;
                };
                ty.is_some_and(is_alias)
                    || init.is_some_and(|init| init != e && hangs_on_alias(cx, init))
            }
            Some(Res::Def(DefKind::Fn, def)) => match cx.hir.get_item(def).map(|item| &item.kind) {
                Some(ItemKind::Fn(f)) if cx.is_local(def) => {
                    f.sig.output.as_ref().is_some_and(is_alias)
                }
                _ => true,
            },
            Some(Res::Def(DefKind::Const | DefKind::Static { .. }, def)) => {
                match cx.hir.get_item(def).map(|item| &item.kind) {
                    Some(ItemKind::Const { ty, .. } | ItemKind::Static { ty, .. }) => is_alias(ty),
                    _ => false,
                }
            }
            _ => false,
        },
        ExprKind::Cast(_, ty) => is_alias(ty),
        _ => false,
    })
}

/// A number, or one with `-` or `!` before it.
fn number<'a>(cx: &BodyCx<'a>, e: ExprId) -> Option<&'a Lit> {
    let e = match cx.kind(e) {
        ExprKind::Unary(UnOp::Neg | UnOp::Not, inner) => *inner,
        _ => e,
    };
    cx.lit(e)
        .filter(|lit| matches!(lit.kind, LitKind::Integer | LitKind::Float))
}

fn unnecessary(
    cx: &BodyCx<'_>,
    e: ExprId,
    inner: ExprId,
    to_ty: &Ty,
    from: Type,
    to: Type,
) -> bool {
    let span = cx.span(e);
    if span.from_expansion() || cx.levels.is_mixed(span) || !cx.wants(UNNECESSARY_CAST) {
        return false;
    }
    if matches!(from.kind(), Kind::RawPtr(..)) && from == to {
        let TyKind::Ptr(_, pointee) = &to_ty.kind else {
            return false;
        };
        // Pointers to types with lifetimes may be cast to change them.
        if is_alias(pointee)
            || matches!(pointee.kind, TyKind::Infer)
            || cx.may_borrow(from)
            || hangs_on_alias(cx, inner)
            || !cx.is_certain(inner)
        {
            return false;
        }
        let message = format!(
            "casting raw pointers to the same type and constness is unnecessary (`{from}` -> `{to}`)"
        );
        cx.replace_maybe(
            UNNECESSARY_CAST,
            e,
            &message,
            "try",
            cx.text_in(inner, span).to_owned(),
        );
        return false;
    }
    if !is_primitive(to_ty) {
        return false;
    }
    if let Some(lit) = number(cx, inner)
        && !cx.is_macro(inner)
    {
        let literal = |text: &str| {
            let kind = if from.is_integral() {
                "integer"
            } else {
                "float"
            };
            let text = text.replace(['(', ')'], "");
            let text = format!("{}_{to}", text.trim_end_matches('.'));
            let is_receiver = cx.role(e) == Role::Receiver && text.starts_with(['-', '!']);
            let text = if is_receiver {
                format!("({text})")
            } else {
                text
            };
            let message = format!("casting {kind} literal to `{to}` is unnecessary");
            cx.replace(UNNECESSARY_CAST, e, &message, "try", text);
        };
        let text = cx.text(inner);
        let kind = if from.is_float() {
            LitKind::Float
        } else {
            LitKind::Integer
        };
        let has_suffix = !lit.suffix.as_str().is_empty();
        let digits = lit.symbol.as_str();
        let unsuffixed = text
            .strip_suffix(lit.suffix.as_str())
            .unwrap_or(text)
            .trim_end_matches('_');
        let is_decimal =
            !digits.starts_with("0x") && !digits.starts_with("0b") && !digits.starts_with("0o");
        if kind == LitKind::Integer
            && to.is_float()
            && is_decimal
            && let Some(value) = urc_ty::consteval::parse_int_lit(digits)
            && value != 0
            && 128 - value.leading_zeros() <= if to == Type::F32 { 23 } else { 52 }
        {
            literal(unsuffixed);
            return true;
        }
        match kind {
            LitKind::Integer if !has_suffix && to.is_integral() => {
                literal(text);
                return false;
            }
            LitKind::Float if !has_suffix && to.is_float() => {
                literal(text);
                return false;
            }
            _ if has_suffix && from == to => {
                literal(unsuffixed);
                return true;
            }
            _ => {}
        }
    }
    if from != to || hangs_on_alias(cx, inner) {
        return false;
    }
    // Without the cast the number could be of another type.
    if !cx.is_certain(inner) && has_bare_number(cx, inner) {
        return false;
    }
    if let Some(local) = cx.local(inner)
        && cx.pat_span(cx.body.local(local).pat).ctxt != cx.span(inner).ctxt
    {
        return false;
    }
    let text = cx.text_in(inner, span);
    let text = match cx
        .parent(e)
        .filter(|&parent| !cx.is_made_up(parent))
        .map(|parent| cx.kind(parent))
    {
        // What was a copy would be the place itself.
        Some(ExprKind::AddrOf(..)) if !cx.span(cx.parent(e).unwrap()).from_expansion() => {
            format!("{{ {text} }}")
        }
        Some(ExprKind::MethodCall { .. }) if cx.role(e) == Role::Receiver => {
            match cx.precedence(inner) < Prec::Postfix {
                true => format!("({text})"),
                false if cx.is_adjusted(e) => format!("{{ {text} }}"),
                false => text.to_owned(),
            }
        }
        Some(ExprKind::Binary(op, ..)) if cx.precedence(inner) <= Prec::of(*op) => {
            format!("({text})")
        }
        Some(ExprKind::Unary(..)) if cx.precedence(inner) < Prec::Prefix => format!("({text})"),
        Some(ExprKind::Cast(..)) if cx.precedence(inner) < Prec::Cast => format!("({text})"),
        _ => text.to_owned(),
    };
    let message = format!("casting to the same type is unnecessary (`{from}` -> `{to}`)");
    cx.replace(UNNECESSARY_CAST, e, &message, "try", text);
    true
}

fn has_bare_number(cx: &BodyCx<'_>, e: ExprId) -> bool {
    tree::any_here(cx.body, e, &mut |e| match cx.kind(e) {
        ExprKind::Lit(lit) => {
            matches!(lit.kind, LitKind::Integer | LitKind::Float) && lit.suffix.as_str().is_empty()
        }
        ExprKind::Path(_) => cx.local(e).is_some_and(|local| !cx.is_local_certain(local)),
        ExprKind::MethodCall { .. } | ExprKind::Call(..) => cx.hangs_on_use(e),
        _ => false,
    })
}

fn char_literal(cx: &BodyCx<'_>, e: ExprId, inner: ExprId, to: Type) {
    if to == Type::U8
        && let Some(lit) = cx.lit(inner)
        && lit.kind == LitKind::Char
        && cx.wants(CHAR_LIT_AS_U8)
    {
        let span = cx.span(e);
        let mut finding = Finding::new(
            CHAR_LIT_AS_U8,
            span,
            "casting a character literal to `u8` truncates",
        )
        .note("`char` is four bytes wide, but `u8` is a single byte");
        if matches!(cx.value(inner), Some(Value::Char(c)) if c < 128) {
            let text = format!("b{}", cx.text_in(inner, span));
            finding = finding.suggest(
                "use a byte literal instead",
                span,
                text,
                Applicability::Exact,
            );
        }
        cx.lint(e, finding);
    }
}

fn pointer_width(cx: &BodyCx<'_>) -> u32 {
    cx.tcx.pointer_width as u32
}

/// How many bits an integer has, and whether that depends on the target.
fn bits(cx: &BodyCx<'_>, ty: Type) -> Option<(u32, bool)> {
    if !ty.is_integral() {
        return None;
    }
    let is_size = matches!(
        ty.kind(),
        Kind::Int(IntTy::Isize) | Kind::Uint(UintTy::Usize)
    );
    let bits = urc_ty::consteval::int_bits(ty, cx.tcx.pointer_width) as u32;
    Some((if is_size { 64 } else { bits }, is_size))
}

/// How many bits a constant takes.
fn constant_bits(cx: &BodyCx<'_>, e: ExprId) -> Option<u32> {
    match cx.constant(e)? {
        Value::Int(v) if v >= 0 => Some(128 - (v as u128).leading_zeros()),
        Value::Big(v) => Some(128 - v.leading_zeros()),
        _ => None,
    }
}

/// How many bits a value can take, by how it's computed.
fn reduced(cx: &BodyCx<'_>, bits: u32, e: ExprId, is_signed: bool) -> u32 {
    let e = cx.initializer(e);
    match cx.kind(e) {
        ExprKind::Cast(inner, _) => reduced(cx, bits, *inner, is_signed),
        ExprKind::Block(block, _) => block.tail.map_or(bits, |e| reduced(cx, bits, e, is_signed)),
        ExprKind::Binary(op, a, b) => match op {
            BinOpKind::Div => {
                let less = match is_signed {
                    true => 0,
                    false => constant_bits(cx, *b).map_or(0, |b| b.saturating_sub(1)),
                };
                reduced(cx, bits, *a, is_signed).saturating_sub(less)
            }
            BinOpKind::Rem => constant_bits(cx, *b)
                .unwrap_or(u32::MAX)
                .min(reduced(cx, bits, *a, is_signed)),
            BinOpKind::BitAnd => constant_bits(cx, *b)
                .unwrap_or(u32::MAX)
                .min(constant_bits(cx, *a).unwrap_or(u32::MAX))
                .min(reduced(cx, bits, *a, is_signed))
                .min(reduced(cx, bits, *b, is_signed)),
            BinOpKind::Shr => {
                let by = match cx.constant(*b) {
                    Some(Value::Int(by)) => by as u32,
                    _ => 0,
                };
                reduced(cx, bits, *a, is_signed).saturating_sub(by)
            }
            _ => bits,
        },
        ExprKind::MethodCall {
            receiver,
            segment,
            args,
        } => match (segment.ident.as_str(), args.as_slice()) {
            _ if is_signed && args.len() == 1 => bits,
            ("min", [most]) => reduced(cx, bits, *receiver, is_signed)
                .min(constant_bits(cx, *most).unwrap_or(u32::MAX)),
            ("clamp", [least, most]) => match (constant_bits(cx, *least), constant_bits(cx, *most))
            {
                (Some(least), Some(most)) => least.max(most),
                _ => bits,
            },
            ("signum", []) => 0,
            (_, [_]) => reduced(cx, bits, *receiver, is_signed),
            _ => bits,
        },
        _ => bits,
    }
}

fn truncation(cx: &BodyCx<'_>, e: ExprId, inner: ExprId, to_ty: &Ty, from: Type, to: Type) {
    if !cx.wants(CAST_POSSIBLE_TRUNCATION) {
        return;
    }
    let suffix = match (bits(cx, from), bits(cx, to)) {
        (Some((from_bits, from_size)), Some((to_bits, to_size))) => {
            let from_bits = reduced(cx, from_bits, inner, from.is_signed());
            let (is_less, suffix) = match (from_size, to_size) {
                (true, true) | (false, false) => (to_bits < from_bits, ""),
                (true, false) if to_bits == 32 => {
                    (from_bits > 32, " on targets with 64-bit wide pointers")
                }
                (true, false) => (to_bits < 32 && from_bits > to_bits, ""),
                (false, true) => (from_bits == 64, " on targets with 32-bit wide pointers"),
            };
            if !is_less {
                return;
            }
            suffix
        }
        (None, Some(_)) => "",
        (None, None) if from == Type::F64 && to == Type::F32 => "",
        _ => return,
    };
    let span = cx.span(e);
    let message = format!("casting `{from}` to `{to}` may truncate the value{suffix}");
    let mut finding = Finding::new(CAST_POSSIBLE_TRUNCATION, span, message).help(
        "if this is intentional allow the lint with `#[allow(clippy::cast_possible_truncation)]` ...",
    );
    if !cx.in_const(e) && !from.is_float() {
        let text = match to_ty.kind {
            TyKind::Infer => format!("{}.try_into()", cx.text_at(inner, Prec::Postfix, span)),
            _ => format!(
                "{}::try_from({})",
                cx.snippet(to_ty.span),
                cx.text_in(inner, span)
            ),
        };
        let help = "... or use `try_from` and handle the error accordingly";
        finding = finding.suggest(help, span, text, Applicability::Unspecified);
    }
    cx.lint(e, finding);
}

/// Suggests `cast_signed` and `cast_unsigned` for types of the same size.
fn sign_method(
    cx: &BodyCx<'_>,
    finding: Finding,
    e: ExprId,
    inner: ExprId,
    from: Type,
    to: Type,
) -> Finding {
    if bits(cx, from) != bits(cx, to) || from.is_signed() == to.is_signed() || !cx.msrv(1, 87) {
        return finding;
    }
    let method = if to.is_signed() {
        "cast_signed()"
    } else {
        "cast_unsigned()"
    };
    let span = cx.span(e);
    let text = format!("{}.{method}", cx.text_at(inner, Prec::Postfix, span));
    let help = format!("if this is intentional, use `{method}` instead");
    finding.suggest(help, span, text, Applicability::Maybe)
}

fn wrap(cx: &BodyCx<'_>, e: ExprId, inner: ExprId, from: Type, to: Type) {
    if !cx.wants(CAST_POSSIBLE_WRAP) || from.is_signed() || !to.is_signed() {
        return;
    }
    let (Some((from_bits, from_size)), Some((to_bits, to_size))) = (bits(cx, from), bits(cx, to))
    else {
        return;
    };
    let on = match (from_size, to_size) {
        (true, true) => None,
        (false, false) if from_bits == to_bits => None,
        (true, false) if matches!(to_bits, 16 | 32 | 64) => Some(to_bits),
        (false, true) if matches!(from_bits, 16 | 32 | 64) => Some(from_bits),
        _ => return,
    };
    let suffix = on.map_or(String::new(), |bits| {
        format!(" on targets with {bits}-bit wide pointers")
    });
    let message = format!("casting `{from}` to `{to}` may wrap around the value{suffix}");
    let mut finding = Finding::new(CAST_POSSIBLE_WRAP, cx.span(e), message);
    if on == Some(16) {
        finding = finding
            .note("`usize` and `isize` may be as small as 16 bits on some platforms")
            .note("for more information see https://doc.rust-lang.org/reference/types/numeric.html#machine-dependent-integer-types");
    }
    cx.lint(e, sign_method(cx, finding, e, inner, from, to));
}

fn precision(cx: &BodyCx<'_>, e: ExprId, from: Type, to: Type) {
    let Some((from_bits, is_size)) = bits(cx, from) else {
        return;
    };
    let (to_bits, mantissa) = match to {
        _ if to == Type::F32 => (32, 23),
        _ if to == Type::F64 => (64, 52),
        _ => return,
    };
    if !cx.wants(CAST_PRECISION_LOSS) || !is_size && from_bits < to_bits {
        return;
    }
    let width = match is_size {
        true => "can be up to 64 bits wide depending on the target architecture".to_owned(),
        false => format!("is {from_bits} bits wide"),
    };
    let message = format!(
        "casting `{from}` to `{to}` may cause a loss of precision (`{from}` {width}, but `{to}`'s mantissa is only {mantissa} bits wide)"
    );
    cx.lint(e, Finding::new(CAST_PRECISION_LOSS, cx.span(e), message));
}

/// Whether a number is negative, if that's known.
fn is_negative(cx: &BodyCx<'_>, e: ExprId) -> Option<bool> {
    match cx.constant(e) {
        Some(Value::Int(v)) => return Some(v < 0),
        Some(Value::Big(_)) => return Some(false),
        _ => {}
    }
    let mut method = cx.method(e)?;
    while matches!(
        method.name,
        "unwrap" | "expect" | "unwrap_unchecked" | "into_ok"
    ) && let Some(inner) = cx.method(method.receiver)
    {
        method = inner;
    }
    match method.name {
        "checked_abs"
        | "saturating_abs"
        | "isqrt"
        | "checked_isqrt"
        | "rem_euclid"
        | "checked_rem_euclid"
        | "wrapping_rem_euclid" => Some(false),
        "pow" | "saturating_pow" | "checked_pow" => {
            let [exponent] = method.args else { return None };
            let is_even = match cx.constant(*exponent) {
                Some(Value::Int(v)) => Some(v % 2 == 0),
                _ => None,
            };
            match (is_negative(cx, method.receiver), is_even) {
                (Some(false), _) | (_, Some(true)) => Some(false),
                (Some(true), Some(false)) => Some(true),
                _ => None,
            }
        }
        _ => None,
    }
}

fn parts(cx: &BodyCx<'_>, e: ExprId, is_product: bool, found: &mut Vec<ExprId>) {
    match cx.kind(e) {
        ExprKind::Binary(BinOpKind::Mul | BinOpKind::Div, a, b) if is_product => {
            parts(cx, *a, is_product, found);
            parts(cx, *b, is_product, found);
        }
        ExprKind::Binary(BinOpKind::Rem | BinOpKind::Shr, a, _) if is_product => found.push(*a),
        ExprKind::Binary(BinOpKind::Add, a, b) if !is_product => {
            parts(cx, *a, is_product, found);
            parts(cx, *b, is_product, found);
        }
        _ => found.push(e),
    }
}

fn sign(cx: &BodyCx<'_>, e: ExprId, inner: ExprId, from: Type, to: Type) {
    if !cx.wants(CAST_SIGN_LOSS) || !to.is_integral() || to.is_signed() {
        return;
    }
    if from.is_integral() {
        if !from.is_signed() || is_negative(cx, inner) == Some(false) {
            return;
        }
        for is_product in [true, false] {
            let mut found = Vec::new();
            parts(cx, inner, is_product, &mut found);
            let signs: Option<Vec<bool>> = found.iter().map(|&e| is_negative(cx, e)).collect();
            if let Some(signs) = signs {
                let negative = signs.iter().filter(|&&is_negative| is_negative).count();
                if negative == 0 || is_product && negative % 2 == 0 {
                    return;
                }
            }
        }
    }
    let message = format!("casting `{from}` to `{to}` may lose the sign of the value");
    let finding = Finding::new(CAST_SIGN_LOSS, cx.span(e), message);
    cx.lint(e, sign_method(cx, finding, e, inner, from, to));
}

fn abs(cx: &BodyCx<'_>, e: ExprId, inner: ExprId, from: Type, to: Type) {
    if !from.is_signed()
        || !from.is_integral()
        || to.is_signed()
        || !to.is_integral()
        || !cx.msrv(1, 51)
    {
        return;
    }
    if let Some(m) = cx.method(inner)
        && m.name == "abs"
        && m.args.is_empty()
        && cx.wants(CAST_ABS_TO_UNSIGNED)
    {
        let is_same_size = bits(cx, from) == bits(cx, to);
        let outer = cx.span(e);
        let span = if is_same_size { outer } else { cx.span(inner) };
        let text = format!(
            "{}.unsigned_abs()",
            cx.text_at(m.receiver, Prec::Postfix, outer)
        );
        let message = format!("casting the result of `{from}::abs()` to {to}");
        let finding = Finding::new(CAST_ABS_TO_UNSIGNED, span, message);
        cx.lint(
            e,
            finding.suggest("replace with", span, text, Applicability::Exact),
        );
    }
}

fn lossless(cx: &BodyCx<'_>, e: ExprId, inner: ExprId, to_ty: &Ty, from: Type, to: Type) {
    if !cx.wants(CAST_LOSSLESS) || cx.in_const(e) {
        return;
    }
    let is_lossless = match (bits(cx, from), bits(cx, to)) {
        (Some((from_bits, false)), Some((to_bits, false))) => {
            from_bits < to_bits && !(from.is_signed() && !to.is_signed())
        }
        (Some((from_bits, false)), None) => {
            to.is_float() && from_bits < if to == Type::F32 { 32 } else { 64 }
        }
        (None, Some(_)) => from == Type::BOOL && cx.msrv(1, 28),
        _ => from == Type::F32 && to == Type::F64,
    };
    let span = cx.span(e);
    if !is_lossless || span.from_expansion() && to_ty.span.ctxt != span.ctxt {
        return;
    }
    let ty = cx.snippet(to_ty.span);
    let has_args = matches!(&to_ty.kind, TyKind::Path(QPath::Resolved(_, path))
        if path.segments.iter().any(|segment| segment.args.is_some()));
    let (help, text) = match to_ty.kind {
        TyKind::Infer => (
            "use `Into::into` instead".to_owned(),
            format!("{}.into()", cx.text_at(inner, Prec::Postfix, span)),
        ),
        _ if has_args => (
            format!("use `<{ty}>::from` instead"),
            format!("<{ty}>::from({})", cx.text_in(inner, span)),
        ),
        _ => (
            format!("use `{ty}::from` instead"),
            format!("{ty}::from({})", cx.text_in(inner, span)),
        ),
    };
    let message = format!("casts from `{from}` to `{to}` can be expressed infallibly using `From`");
    let finding = Finding::new(CAST_LOSSLESS, span, message)
        .help("an `as` cast can become silently lossy if the types change in the future")
        .suggest(help, span, text, Applicability::Exact);
    cx.lint(e, finding);
}

fn is_constructor(cx: &BodyCx<'_>, e: ExprId) -> Option<(DefId, CtorKind)> {
    let def = cx.path_def(e)?;
    match cx.hir.def_kind(def) {
        DefKind::Ctor(CtorOf::Variant, kind) => Some((def, kind)),
        DefKind::Variant => Some((def, CtorKind::Const)),
        _ => None,
    }
}

fn variant(cx: &BodyCx<'_>, e: ExprId, inner: ExprId, from: Type, to: Type) {
    let span = cx.span(e);
    if matches!(from.kind(), Kind::FnDef(..)) && is_constructor(cx, inner).is_some() {
        cx.lint(
            e,
            Finding::new(
                CAST_ENUM_CONSTRUCTOR,
                span,
                "cast of an enum tuple constructor to an integer",
            ),
        );
        return;
    }
    let Kind::Adt(def, _) = *from.kind() else {
        return;
    };
    if !(cx.wants(CAST_ENUM_TRUNCATION) || cx.wants(CAST_POSSIBLE_TRUNCATION)) {
        return;
    }
    let adt = cx.tcx.adt_def(def);
    let Some((to_bits, to_size)) = bits(cx, to) else {
        return;
    };
    let values = urc_mir::discriminants(cx.tcx, &adt);
    let width = |value: i128| match value < 0 {
        true => 128 - (-(value + 1)).leading_zeros() + 1,
        false => 128 - value.leading_zeros(),
    };
    let one = is_constructor(cx, inner).and_then(|(ctor, _)| {
        let variant = match cx.hir.def_kind(ctor) {
            DefKind::Variant => ctor,
            _ => cx.hir.parent(ctor)?,
        };
        let at = adt
            .variants
            .iter()
            .position(|v| v.def == variant || v.def == ctor)?;
        Some((at, adt.variants[at].name))
    });
    let from_bits = match one {
        Some((at, _)) => values.get(at).copied().map_or(0, width),
        None => {
            let (min, max) = (
                values.iter().min().copied().unwrap_or(0),
                values.iter().max().copied().unwrap_or(0),
            );
            let unsigned = if max < 0 {
                0
            } else {
                128 - max.leading_zeros()
            };
            match min < 0 {
                true => width(min).max(unsigned + 1),
                false => unsigned,
            }
        }
    };
    let is_size = adt
        .repr
        .int
        .is_none_or(|int| matches!(int, PrimTy::Int(IntTy::Isize) | PrimTy::Uint(UintTy::Usize)));
    let suffix = match (is_size, to_size) {
        (_, false) if from_bits > to_bits => "",
        (false, true) if from_bits > 64 => "",
        (false, true) if from_bits > 32 => " on targets with 32-bit wide pointers",
        _ => return,
    };
    match one {
        Some((_, name)) => {
            let message =
                format!("casting `{from}::{name}` to `{to}` will truncate the value{suffix}");
            cx.lint(e, Finding::new(CAST_ENUM_TRUNCATION, span, message));
        }
        None => {
            let message = format!("casting `{from}` to `{to}` may truncate the value{suffix}");
            let help = "if this is intentional allow the lint with `#[allow(clippy::cast_possible_truncation)]` ...";
            cx.lint(
                e,
                Finding::new(CAST_POSSIBLE_TRUNCATION, span, message).help(help),
            );
        }
    }
}

fn function(cx: &BodyCx<'_>, e: ExprId, inner: ExprId, from: Type, to: Type) {
    if !matches!(from.kind(), Kind::FnDef(..) | Kind::FnPtr(_)) {
        return;
    }
    let span = cx.span(e);
    let text = cx.text_in(inner, span);
    if cx.wants(FN_TO_NUMERIC_CAST_ANY) {
        let message = format!("casting function pointer `{text}` to `{to}`");
        let finding = Finding::new(FN_TO_NUMERIC_CAST_ANY, span, message);
        let help = "did you mean to invoke the function?";
        cx.lint(
            e,
            finding.suggest(
                help,
                span,
                format!("{text}() as {to}"),
                Applicability::Maybe,
            ),
        );
    }
    let Some((_, is_size)) = bits(cx, to) else {
        return;
    };
    let to_bits = urc_ty::consteval::int_bits(to, cx.tcx.pointer_width) as u32;
    if to_bits < pointer_width(cx) {
        let message =
            format!("casting function pointer `{text}` to `{to}`, which truncates the value");
        cx.replace_maybe(
            FN_TO_NUMERIC_CAST_WITH_TRUNCATION,
            e,
            &message,
            "try",
            format!("{text} as usize"),
        );
    } else if !(is_size && !to.is_signed()) {
        let message = format!("casting function pointer `{text}` to `{to}`");
        cx.replace_maybe(
            FN_TO_NUMERIC_CAST,
            e,
            &message,
            "try",
            format!("{text} as usize"),
        );
    }
}

/// `u16::max as usize`
fn method_name(cx: &BodyCx<'_>, e: ExprId, inner: ExprId, from: Type, to: Type) {
    let Kind::FnDef(def, args) = *from.kind() else {
        return;
    };
    let Some((of, name)) = cx.std_name(def).and_then(|name| name.split_once("::")) else {
        return;
    };
    let constant = match name {
        "max" | "maximum" | "max_value" => "MAX",
        "min" | "minimum" | "min_value" => "MIN",
        _ => return,
    };
    let ty = match of {
        "Ord" => match args.as_slice().first().and_then(|arg| arg.as_ty()) {
            Some(ty) if ty.is_numeric() || ty == Type::CHAR => ty_to_string(ty),
            _ => return,
        },
        "f32" | "f64" | "char" => of.to_owned(),
        _ if INTS.contains(&of) => of.to_owned(),
        _ => return,
    };
    let message = format!(
        "casting function pointer `{}` to `{to}`",
        cx.text_in(inner, cx.span(e))
    );
    let help = "did you mean to use the associated constant?";
    cx.replace_maybe(
        CONFUSING_METHOD_TO_NUMERIC_CAST,
        e,
        &message,
        help,
        format!("{ty}::{constant} as {to}"),
    );
}

fn underscore(cx: &BodyCx<'_>, e: ExprId, to_ty: &Ty, to: Type) {
    if cx.wants(AS_UNDERSCORE) && matches!(to_ty.kind, TyKind::Infer) {
        let finding = Finding::new(AS_UNDERSCORE, cx.span(e), "using `as _` conversion");
        let help = "consider giving the type explicitly";
        cx.lint(
            e,
            finding.suggest(help, to_ty.span, ty_to_string(to), Applicability::Exact),
        );
    }
    if cx.wants(AS_POINTER_UNDERSCORE)
        && let TyKind::Ptr(_, pointee) = &to_ty.kind
        && matches!(pointee.kind, TyKind::Infer)
    {
        let finding = Finding::new(
            AS_POINTER_UNDERSCORE,
            to_ty.span,
            "using inferred pointer cast",
        );
        cx.lint(
            e,
            finding.suggest(
                "use explicit type",
                to_ty.span,
                ty_to_string(to),
                Applicability::Exact,
            ),
        );
    }
}

/// `ty` as an argument of a function that makes a pointer.
fn turbofish(cx: &BodyCx<'_>, to_ty: &Ty) -> Option<String> {
    match &to_ty.kind {
        TyKind::Infer => Some(String::new()),
        TyKind::Ptr(_, ty) if matches!(ty.kind, TyKind::Infer) => Some(String::new()),
        TyKind::Ptr(_, ty) => Some(format!("::<{}>", cx.snippet(ty.span))),
        _ => None,
    }
}

fn to_pointer(
    cx: &BodyCx<'_>,
    e: ExprId,
    inner: ExprId,
    to_ty: &Ty,
    from: Type,
    (to, pointee, mutability): (Type, Type, Mutability),
) {
    let span = cx.span(e);
    let std = cx.std();
    let is_mut = mutability == Mutability::Mut;
    // `slice::from_raw_parts(p, n) as *const [T]`
    let made = cx.peel_unsafe(inner);
    if matches!(pointee.kind(), Kind::Slice(_))
        && let ExprKind::Call(_, args) = cx.kind(made)
        && let Some(name) = cx
            .std_call(made)
            .and_then(|name| name.strip_prefix("raw::"))
        && matches!(name, "from_raw_parts" | "from_raw_parts_mut")
        && cx.span(inner).ctxt == span.ctxt
        && cx.msrv(1, 42)
    {
        let text = format!(
            "{std}::ptr::slice_{name}({}, {})",
            cx.text_in(args[0], span),
            cx.text_in(args[1], span)
        );
        let message = format!("casting the result of `{name}` to {to}");
        cx.replace(CAST_SLICE_FROM_RAW_PARTS, e, &message, "replace with", text);
    }
    if cx.is_lit(inner, 0)
        && (cx.msrv(1, 24) || !cx.in_const(e))
        && !cx.span(inner).from_expansion()
        && matches!(to_ty.kind, TyKind::Ptr(..))
    {
        let (message, function) = match is_mut {
            true => ("`0 as *mut _` detected", "null_mut"),
            false => ("`0 as *const _` detected", "null"),
        };
        let args = turbofish(cx, to_ty).unwrap_or_default();
        cx.replace(
            ZERO_PTR,
            e,
            message,
            "try",
            format!("{std}::ptr::{function}{args}()"),
        );
        return;
    }
    dangling(cx, e, inner, to_ty, pointee, is_mut);
    if let Kind::Ref(..) = from.kind()
        && matches!(to_ty.kind, TyKind::Ptr(..) | TyKind::Infer)
    {
        from_reference(cx, e, inner, to_ty, is_mut);
    }
    let Kind::RawPtr(from_pointee, from_mutability) = *from.kind() else {
        return;
    };
    alignment(cx, e, from, to, from_pointee, pointee);
    if from_mutability == mutability && cx.wants(PTR_AS_PTR) && cx.msrv(1, 38) {
        let is_sized = !matches!(
            pointee.kind(),
            Kind::Slice(_) | Kind::Str | Kind::Dynamic(_)
        ) && cx.implements(pointee, "Sized");
        if let Some(args) = turbofish(cx, to_ty)
            && is_sized
        {
            let message = "`as` casting between raw pointers without changing their constness";
            let (help, text) = match cx.std_call(inner) {
                Some("ptr::null" | "ptr::null_mut") => {
                    let text = cx.text_in(inner, span);
                    let path = text
                        .split("::<")
                        .next()
                        .unwrap_or(text)
                        .trim_end_matches("()");
                    ("try call directly", format!("{path}{args}()"))
                }
                _ => (
                    "try `pointer::cast`, a safer alternative",
                    format!("{}.cast{args}()", cx.text_at(inner, Prec::Postfix, span)),
                ),
            };
            cx.replace(PTR_AS_PTR, e, message, help, text);
        }
    }
    if from_mutability != mutability && from_pointee == pointee && !cx.may_borrow(pointee) {
        constness(cx, e, inner, is_mut);
    }
    if is_mut
        && from_mutability == Mutability::Not
        && let Some(m) = cx.method(cx.peel_blocks(inner))
        && m.name == "as_ptr"
        && m.args.is_empty()
        && let Some(def) = cx.callee(cx.peel_blocks(inner))
        && cx
            .tcx
            .fn_sig(def)
            .inputs()
            .first()
            .is_some_and(|ty| matches!(ty.kind(), Kind::Ref(_, Mutability::Not)))
        && !matches!(
            cx.std_name(def),
            Some("CStr::as_ptr" | "NonNull::as_ptr" | "Cell::as_ptr" | "RefCell::as_ptr")
        )
    {
        let message = format!("casting the result of `as_ptr` to *mut {pointee}");
        let text = format!("{}.as_mut_ptr()", cx.text_in(m.receiver, span));
        cx.replace_maybe(AS_PTR_CAST_MUT, e, &message, "replace with", text);
    }
}

fn constness(cx: &BodyCx<'_>, e: ExprId, inner: ExprId, is_mut: bool) {
    if !cx.wants(PTR_CAST_CONSTNESS) {
        return;
    }
    let span = cx.span(e);
    if let Some(name @ ("ptr::null" | "ptr::null_mut")) = cx.std_call(inner)
        && let Some((_, args)) = cx.text_in(inner, span).split_once("::<")
    {
        let (source, target, function) = match name {
            "ptr::null" => ("const", "mutable", "null_mut"),
            _ => ("mutable", "const", "null"),
        };
        let message =
            format!("`as` casting to make a {source} null pointer into a {target} null pointer");
        let text = format!("{}::ptr::{function}::<{args}", cx.std());
        cx.replace(
            PTR_CAST_CONSTNESS,
            e,
            &message,
            &format!("use `{function}()` directly instead"),
            text,
        );
        return;
    }
    if cx.msrv(1, 65) {
        let constness = if is_mut { "mut" } else { "const" };
        let text = format!(
            "{}.cast_{constness}()",
            cx.text_at(inner, Prec::Postfix, span)
        );
        let message = "`as` casting between raw pointers while changing only its constness";
        let help = format!("try `pointer::cast_{constness}`, a safer alternative");
        cx.replace(PTR_CAST_CONSTNESS, e, message, &help, text);
    }
}

/// `&x as *const T` and `r as *const T`
fn from_reference(cx: &BodyCx<'_>, e: ExprId, inner: ExprId, to_ty: &Ty, is_mut: bool) {
    let span = cx.span(e);
    if let ExprKind::AddrOf(BorrowKind::Ref, _, place) = cx.kind(inner)
        && is_place(cx, *place)
        && cx.msrv(1, 51)
        && matches!(&to_ty.kind, TyKind::Ptr(_, ty) if matches!(ty.kind, TyKind::Infer)
            || !matches!(ty.kind, TyKind::TraitObject(..)))
    {
        if cx.wants(BORROW_AS_PTR) {
            let (new, old) = if is_mut {
                ("mut", "addr_of_mut")
            } else {
                ("const", "addr_of")
            };
            let text = match cx.msrv(1, 82) {
                true => format!("&raw {new} {}", cx.text_at(*place, Prec::Prefix, span)),
                false => format!("{}::ptr::{old}!({})", cx.std(), cx.text_in(*place, span)),
            };
            cx.replace(BORROW_AS_PTR, e, "borrow as raw pointer", "try", text);
        }
        return;
    }
    // As the initializer of a `let` the value lives longer than as an argument.
    let is_kept = matches!(cx.kind(inner), ExprKind::AddrOf(..))
        && (cx.let_of(e).is_some() || cx.body.value == e);
    if cx.wants(REF_AS_PTR) && cx.msrv(1, 76) && !is_kept {
        let function = if is_mut { "from_mut" } else { "from_ref" };
        let args = turbofish(cx, to_ty).unwrap_or_default();
        let text = format!(
            "{}::ptr::{function}{args}({})",
            cx.std(),
            cx.text_in(inner, span)
        );
        let help = format!("try `ptr::{function}`");
        cx.replace(REF_AS_PTR, e, "reference as raw pointer", &help, text);
    }
}

/// `let p: *const i32 = &x;`
pub fn borrow(cx: &BodyCx<'_>, e: ExprId, place: ExprId) {
    if !cx.wants(BORROW_AS_PTR)
        || !cx.msrv(1, 82)
        || cx.span(e).from_expansion()
        || !is_place(cx, place)
        || cx
            .parent(e)
            .is_some_and(|p| matches!(cx.kind(p), ExprKind::Cast(..)))
    {
        return;
    }
    let steps = cx.types.adjustments.get(&e).map_or(&[][..], |steps| steps);
    if let [deref, raw] = steps
        && matches!(deref.kind, Adjust::Deref(None))
        && let Adjust::RawBorrow(mutability) = raw.kind
    {
        let new = if mutability == Mutability::Mut {
            "mut"
        } else {
            "const"
        };
        let text = format!("&raw {new} {}", cx.text_at(place, Prec::Prefix, cx.span(e)));
        cx.replace(
            BORROW_AS_PTR,
            e,
            "implicit borrow as raw pointer",
            "use a raw pointer instead",
            text,
        );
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

/// `4 as *const u32`, `align_of::<T>() as *mut T`
fn dangling(cx: &BodyCx<'_>, e: ExprId, inner: ExprId, to_ty: &Ty, pointee: Type, is_mut: bool) {
    if !cx.wants(MANUAL_DANGLING_PTR) || !cx.msrv(1, 84) || !matches!(to_ty.kind, TyKind::Ptr(..)) {
        return;
    }
    let value = cx.initializer(inner);
    let is_dangling = match cx.kind(value) {
        ExprKind::Call(f, _) if cx.std_path(*f) == Some("mem::align_of") => match *cx.ty(*f).kind()
        {
            Kind::FnDef(_, args) => {
                args.as_slice().first().and_then(|arg| arg.as_ty()) == Some(pointee)
            }
            _ => false,
        },
        _ => match cx.int_lit(value) {
            Some(value) if value != 0 => cx
                .align_of(pointee)
                .is_some_and(|align| value <= align as u128),
            _ => false,
        },
    };
    if is_dangling
        && !matches!(
            pointee.kind(),
            Kind::Slice(_) | Kind::Str | Kind::Dynamic(_)
        )
    {
        let function = if is_mut { "dangling_mut" } else { "dangling" };
        let args = turbofish(cx, to_ty).unwrap_or_default();
        let text = format!("{}::ptr::{function}{args}()", cx.std());
        cx.replace(
            MANUAL_DANGLING_PTR,
            e,
            "manual creation of a dangling pointer",
            "use",
            text,
        );
    }
}

fn alignment(cx: &BodyCx<'_>, e: ExprId, from: Type, to: Type, a: Type, b: Type) {
    if !cx.wants(CAST_PTR_ALIGNMENT) || cx.is(a, "c_void") {
        return;
    }
    let (Some(from_align), Some(to_align)) = (cx.align_of(a), cx.align_of(b)) else {
        return;
    };
    if from_align >= to_align || cx.size_of(a) == Some(0) {
        return;
    }
    let is_unaligned = |name: &str| {
        matches!(
            name,
            "read_unaligned"
                | "write_unaligned"
                | "unaligned_volatile_load"
                | "unaligned_volatile_store"
        )
    };
    if let Some(parent) = cx.parent(e)
        && let Some(name) = cx.std_call(parent)
        && matches!(cx.role(e), Role::Receiver | Role::Arg(0))
        && is_unaligned(name.rsplit("::").next().unwrap_or(name))
    {
        return;
    }
    let message = format!(
        "casting from `{from}` to a more-strictly-aligned pointer (`{to}`) ({from_align} < {to_align} bytes)"
    );
    cx.lint(e, Finding::new(CAST_PTR_ALIGNMENT, cx.span(e), message));
}

/// `p.cast::<T>()` and `slice::from_raw_parts` where a pointer is wanted.
pub fn call(cx: &BodyCx<'_>, e: ExprId) {
    if let Some(m) = cx.method(e)
        && let "cast_mut" | "cast_const" = m.name
        && matches!(cx.std_call(m.receiver), Some("ptr::null" | "ptr::null_mut"))
        && cx.std_call(e).is_some()
        && !cx.span(e).from_expansion()
    {
        constness(cx, e, m.receiver, m.name == "cast_mut");
    }
    if let Some(m) = cx.method(e)
        && m.name == "cast"
        && m.args.is_empty()
        && matches!(cx.kind(e), ExprKind::MethodCall { segment, .. } if segment.args.is_some())
        && let (Kind::RawPtr(a, _), Kind::RawPtr(b, _)) =
            (cx.ty(m.receiver).kind(), cx.ty(e).kind())
    {
        alignment(cx, e, cx.ty(m.receiver), cx.ty(e), *a, *b);
    }
    if let ExprKind::Call(_, args) = cx.kind(e)
        && args.len() == 2
        && let Some(name) = cx.std_call(e).and_then(|name| name.strip_prefix("raw::"))
        && matches!(name, "from_raw_parts" | "from_raw_parts_mut")
        && !cx.span(e).from_expansion()
        && matches!(cx.ty_adjusted(e).kind(), Kind::RawPtr(ty, _) if matches!(ty.kind(), Kind::Slice(_)))
        && !cx
            .parent(e)
            .is_some_and(|parent| matches!(cx.kind(parent), ExprKind::Cast(..)))
        && cx.msrv(1, 42)
    {
        let span = cx.span(e);
        let text = format!(
            "{}::ptr::slice_{name}({}, {})",
            cx.std(),
            cx.text_in(args[0], span),
            cx.text_in(args[1], span)
        );
        let message = format!(
            "implicitly casting the result of `{name}` to `{}`",
            cx.ty_adjusted(e)
        );
        cx.replace(CAST_SLICE_FROM_RAW_PARTS, e, &message, "replace_with", text);
    }
}

/// What a block evaluates to.
fn result(cx: &BodyCx<'_>, mut e: ExprId) -> ExprId {
    while let ExprKind::Block(
        Block {
            tail: Some(tail), ..
        },
        None,
    ) = cx.kind(e)
    {
        e = *tail;
    }
    e
}

/// `p as *const [u8] as *const [u32]`, seen from the outermost cast.
pub fn slices(cx: &BodyCx<'_>, e: ExprId) {
    if !cx.wants(CAST_SLICE_DIFFERENT_SIZES) || !cx.msrv(1, 42) {
        return;
    }
    let element = |ty: Type| match *ty.kind() {
        Kind::RawPtr(slice, mutability) => match *slice.kind() {
            Kind::Slice(ty) => Some((ty, mutability)),
            _ => None,
        },
        _ => None,
    };
    let mut whole = e;
    while let Some(parent) = cx.parent(whole)
        && matches!(cx.kind(parent), ExprKind::Block(..))
        && cx.peel_blocks(parent) == cx.peel_blocks(e)
    {
        whole = parent;
    }
    let Some((end, mutability)) = element(cx.ty(e)) else {
        return;
    };
    let mut value = whole;
    while cx.role(value) == Role::Tail
        && let Some(parent) = cx.parent(value)
    {
        value = parent;
    }
    if cx
        .parent(value)
        .is_some_and(|parent| matches!(cx.kind(parent), ExprKind::Cast(..)))
    {
        return;
    }
    let (mut left, mut start) = (e, None);
    while let ExprKind::Cast(inner, _) = cx.kind(result(cx, left)) {
        let Some(found) = element(cx.ty(*inner)) else {
            if start.is_none() {
                return;
            }
            break;
        };
        (left, start) = (*inner, Some(found.0));
    }
    let Some(start) = start else { return };
    let (Some(from), Some(to)) = (cx.size_of(start), cx.size_of(end)) else {
        return;
    };
    if from == to || from == 0 || to == 0 {
        return;
    }
    let (suffix, keyword) = if mutability == Mutability::Mut {
        ("_mut", "mut")
    } else {
        ("", "const")
    };
    let message = format!(
        "casting between raw pointers to `[{start}]` (element size {from}) and `[{end}]` (element size {to}) does not adjust the count"
    );
    let text = format!(
        "core::ptr::slice_from_raw_parts{suffix}({} as *{keyword} {end}, ..)",
        cx.text(left)
    );
    let help = format!("replace with `ptr::slice_from_raw_parts{suffix}`");
    let span = cx.span(whole);
    cx.lint(
        e,
        Finding::new(CAST_SLICE_DIFFERENT_SIZES, span, message).suggest(
            help,
            span,
            text,
            Applicability::Placeholders,
        ),
    );
}

// -------------------------------------------------------------------------------------------
// `std::u32::MAX`

const FLOAT_CONSTS: [&str; 15] = [
    "DIGITS",
    "EPSILON",
    "INFINITY",
    "MANTISSA_DIGITS",
    "MAX",
    "MAX_10_EXP",
    "MAX_EXP",
    "MIN",
    "MIN_10_EXP",
    "MIN_EXP",
    "MIN_POSITIVE",
    "NAN",
    "NEG_INFINITY",
    "RADIX",
    "",
];

fn is_legacy(module: &str, name: &str) -> bool {
    match module {
        "f32" | "f64" => FLOAT_CONSTS.contains(&name),
        _ => INTS.contains(&module) && matches!(name, "MIN" | "MAX"),
    }
}

pub fn legacy_constant(cx: &BodyCx<'_>, e: ExprId) {
    if !cx.wants(LEGACY_NUMERIC_CONSTANTS) || !cx.msrv(1, 43) {
        return;
    }
    let ExprKind::Path(QPath::Resolved(None, path)) = cx.kind(e) else {
        return;
    };
    let Res::Def(DefKind::Const, def) = path.res else {
        return;
    };
    let Some((module, name)) = cx.std_name(def).and_then(|name| name.split_once("::")) else {
        return;
    };
    let is_canonical = matches!(path.segments.as_slice(), [a, b]
        if a.args.is_none() && b.args.is_none() && a.ident.as_str() == module && b.ident.as_str() == name);
    if is_legacy(module, name) && !is_canonical {
        let message = "usage of a legacy numeric constant";
        cx.replace(
            LEGACY_NUMERIC_CONSTANTS,
            e,
            message,
            "use the associated constant instead",
            format!("{module}::{name}"),
        );
    }
}

pub fn legacy_method(cx: &BodyCx<'_>, e: ExprId, f: ExprId) {
    if let ExprKind::Path(QPath::TypeRelative(ty, segment)) = cx.kind(f)
        && let name @ ("max_value" | "min_value") = segment.ident.as_str()
        && let Some((of, _)) = cx.std_path(f).and_then(|name| name.split_once("::"))
        && INTS.contains(&of)
        && ty.span.ctxt == segment.ident.span.ctxt
        && cx.msrv(1, 43)
    {
        let text = format!("{}::{}", cx.snippet(ty.span), &name[..3].to_uppercase());
        let message = "usage of a legacy numeric method";
        cx.replace(
            LEGACY_NUMERIC_CONSTANTS,
            e,
            message,
            "use the associated constant instead",
            text,
        );
    }
}

pub fn legacy_import(cx: &mut EarlyCx<'_>, tree: &ast::UseTree, before: &[String]) {
    if !cx.is_on(LEGACY_NUMERIC_CONSTANTS) || !cx.msrv(1, 43) || tree.prefix.span.from_expansion() {
        return;
    }
    let mut path = before.to_vec();
    path.extend(
        tree.prefix
            .segments
            .iter()
            .map(|segment| segment.ident.as_str().to_owned()),
    );
    path.retain(|name| !name.starts_with('{'));
    if let ast::UseTreeKind::Nested { items, .. } = &tree.kind {
        items
            .iter()
            .for_each(|(tree, _)| legacy_import(cx, tree, &path));
        return;
    }
    let path: Vec<&str> = path.iter().map(String::as_str).collect();
    let (module, name) = match path.as_slice() {
        ["std" | "core", module] if INTS.contains(module) => (*module, None),
        ["std" | "core", module, name] if is_legacy(module, name) => (*module, Some(*name)),
        _ => return,
    };
    let is_glob = matches!(tree.kind, ast::UseTreeKind::Glob);
    let message = match name {
        None => "importing legacy numeric constants",
        Some(_) => "importing a legacy numeric constant",
    };
    let finding = Finding::new(LEGACY_NUMERIC_CONSTANTS, tree.prefix.span, message);
    let finding = match name {
        None if is_glob => finding.help(format!(
            "remove this import and use associated constants `{module}::<CONST>` from the primitive type instead"
        )),
        None => finding.help("remove this import").note(format!(
            "then `{module}::<CONST>` will resolve to the respective associated constant"
        )),
        Some(name) => finding.help(format!(
            "remove this import and use the associated constant `{module}::{name}` from the primitive type instead"
        )),
    };
    cx.emit(finding);
}
