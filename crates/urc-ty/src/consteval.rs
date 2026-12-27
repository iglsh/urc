//! Evaluating constant expressions that types depend on (array lengths, const generic
//! arguments, enum discriminants) where that's possible straight from the HIR: literals,
//! arithmetic, casts, other constants. Anything else stays unevaluated until monomorphized
//! code is const-evaluated by the MIR interpreter.

use crate::TyCtxt;
use crate::lower_ty::TyLowerer;
use crate::ty::*;
use std::sync::Arc;
use urc_hir as hir;
use urc_hir::{BinOpKind, BodyId, CtorOf, DefId, DefKind, Res, UnOp};
use urc_span::FxHashMap;
use urc_syntax::token::LitKind;

type ConstQuery = (usize, BodyId, Ty, Args, bool);
thread_local! {
    static ACTIVE_CONSTS: std::cell::RefCell<Vec<ConstQuery>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

/// Parse directly at the literal's precision. Parsing f32 through f64 can
/// double-round decimals immediately beside an f32 rounding midpoint.
pub fn parse_float_lit(text: &str, ty: Ty) -> Option<u128> {
    if text.as_bytes().contains(&b'_') {
        return parse_float_lit(&text.replace('_', ""), ty);
    }
    match ty {
        Ty::F32 => Some(text.parse::<f32>().ok()?.to_bits() as u128),
        Ty::F64 => Some(text.parse::<f64>().ok()?.to_bits() as u128),
        _ => None,
    }
}

pub fn eval_float_binary(op: BinOpKind, ty: Ty, a: u128, b: u128) -> Option<u128> {
    macro_rules! evaluate {
        ($float:ty, $bits:ty) => {{
            let a = <$float>::from_bits(a as $bits);
            let b = <$float>::from_bits(b as $bits);
            Some(match op {
                BinOpKind::Add => (a + b).to_bits() as u128,
                BinOpKind::Sub => (a - b).to_bits() as u128,
                BinOpKind::Mul => (a * b).to_bits() as u128,
                BinOpKind::Div => (a / b).to_bits() as u128,
                BinOpKind::Rem => (a % b).to_bits() as u128,
                BinOpKind::Eq => (a == b) as u128,
                BinOpKind::Ne => (a != b) as u128,
                BinOpKind::Lt => (a < b) as u128,
                BinOpKind::Le => (a <= b) as u128,
                BinOpKind::Gt => (a > b) as u128,
                BinOpKind::Ge => (a >= b) as u128,
                _ => return None,
            })
        }};
    }
    match ty {
        Ty::F32 => evaluate!(f32, u32),
        Ty::F64 => evaluate!(f64, u64),
        _ => None,
    }
}

/// Numeric floating casts, using the target pointer width and saturating
/// float-to-integer conversions. Results use the destination scalar width.
pub fn cast_float_bits(bits: u128, source: Ty, target: Ty, pointer_width: u32) -> Option<u128> {
    let result = if source.is_integral() && target.is_float() {
        let signed = sext(bits, source, pointer_width);
        match target {
            Ty::F32 if source.is_signed() => (signed as f32).to_bits() as u128,
            Ty::F32 => (bits as f32).to_bits() as u128,
            Ty::F64 if source.is_signed() => (signed as f64).to_bits() as u128,
            Ty::F64 => (bits as f64).to_bits() as u128,
            _ => return None,
        }
    } else if source.is_float() && target.is_float() {
        match (source, target) {
            (Ty::F32, Ty::F64) => (f32::from_bits(bits as u32) as f64).to_bits() as u128,
            (Ty::F64, Ty::F32) => (f64::from_bits(bits as u64) as f32).to_bits() as u128,
            (Ty::F32, Ty::F32) | (Ty::F64, Ty::F64) => bits,
            _ => return None,
        }
    } else {
        macro_rules! cast_float {
            ($value:expr) => {{
                let value = $value;
                match target {
                    Ty::I8 => (value as i8) as u128,
                    Ty::I16 => (value as i16) as u128,
                    Ty::I32 => (value as i32) as u128,
                    Ty::I64 => (value as i64) as u128,
                    Ty::I128 => (value as i128) as u128,
                    Ty::U8 => (value as u8) as u128,
                    Ty::U16 => (value as u16) as u128,
                    Ty::U32 => (value as u32) as u128,
                    Ty::U64 => (value as u64) as u128,
                    Ty::U128 => value as u128,
                    Ty::ISIZE if pointer_width == 32 => (value as i32) as u128,
                    Ty::ISIZE => (value as i64) as u128,
                    Ty::USIZE if pointer_width == 32 => (value as u32) as u128,
                    Ty::USIZE => (value as u64) as u128,
                    _ => return None,
                }
            }};
        }
        match source {
            Ty::F32 => cast_float!(f32::from_bits(bits as u32)),
            Ty::F64 => cast_float!(f64::from_bits(bits as u64)),
            _ => return None,
        }
    };
    Some(if target.is_integral() {
        mask(result, target, pointer_width)
    } else {
        result
    })
}

/// Parses an integer literal's text (`0x_ff`, `1_000`, `0b1`) into its value.
pub fn parse_int_lit(text: &str) -> Option<u128> {
    let t = text.replace('_', "");
    let (digits, radix) = if let Some(r) = t.strip_prefix("0x") {
        (r.to_string(), 16)
    } else if let Some(r) = t.strip_prefix("0o") {
        (r.to_string(), 8)
    } else if let Some(r) = t.strip_prefix("0b") {
        (r.to_string(), 2)
    } else {
        (t, 10)
    };
    u128::from_str_radix(&digits, radix).ok()
}

/// The bits of a `char` literal's text (escapes processed).
pub fn parse_char_lit(text: &str) -> Option<u32> {
    let s = urc_resolve_unescape(text)?;
    let mut chars = s.chars();
    let c = chars.next()?;
    if chars.next().is_some() {
        return None;
    }
    Some(c as u32)
}

/// What a `\` at the end of a line skips on the next ones.
pub fn is_skipped_space(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\n' | '\r')
}

fn urc_resolve_unescape(text: &str) -> Option<String> {
    // The same escapes as strings.
    let mut out = String::new();
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        match chars.next()? {
            'n' => out.push('\n'),
            'r' => out.push('\r'),
            't' => out.push('\t'),
            '\\' => out.push('\\'),
            '0' => out.push('\0'),
            '\'' => out.push('\''),
            '"' => out.push('"'),
            '\n' => {
                while chars.peek().is_some_and(|&c| is_skipped_space(c)) {
                    chars.next();
                }
            }
            'x' => {
                let hex: String = [chars.next()?, chars.next()?].iter().collect();
                out.push(u8::from_str_radix(&hex, 16).ok()? as char);
            }
            'u' => {
                chars.next()?;
                let mut hex = String::new();
                for c in chars.by_ref() {
                    if c == '}' {
                        break;
                    }
                    if c != '_' {
                        hex.push(c);
                    }
                }
                out.push(char::from_u32(u32::from_str_radix(&hex, 16).ok()?)?);
            }
            _ => return None,
        }
    }
    Some(out)
}

#[derive(Clone, Debug)]
enum Val {
    /// A numeric, `bool` or `char` value, as bits of the given type.
    Bits(u128, Ty),
    /// A const parameter.
    Param(Const),
    /// Immutable string and byte slices passed through const function calls.
    Bytes(ByteSlice, LitKind),
    ByteRef(u8),
    Tuple(Vec<Val>),
    /// An initialized struct whose fields are not needed by this evaluation.
    Struct,
    Return(Box<Val>),
    Break(hir::LoopId, Box<Val>),
}

impl Val {
    fn is_control_flow(&self) -> bool {
        matches!(self, Self::Return(_) | Self::Break(..))
    }
}

#[derive(Clone, Debug)]
struct ByteSlice {
    storage: Arc<[u8]>,
    range: std::ops::Range<usize>,
}

impl ByteSlice {
    fn new(bytes: Vec<u8>) -> Self {
        let len = bytes.len();
        Self {
            storage: bytes.into(),
            range: 0..len,
        }
    }

    fn as_bytes(&self) -> &[u8] {
        &self.storage[self.range.clone()]
    }

    fn middle(&self, before: usize, after: usize) -> Self {
        Self {
            storage: self.storage.clone(),
            range: self.range.start + before..self.range.end - after,
        }
    }
}

type ConstLayout<'a> = &'a dyn Fn(Ty) -> Option<(u128, u128)>;

const EARLY_CONST_FUEL: u32 = 16_384;

struct EvalContext<'a> {
    locals: FxHashMap<hir::LocalId, Val>,
    /// Locals of whoever asked, who wouldn't see an assignment to them.
    given: Vec<hir::LocalId>,
    layout: Option<ConstLayout<'a>>,
    return_ty: Option<Ty>,
    fuel: &'a std::cell::Cell<u32>,
}

impl<'a> EvalContext<'a> {
    fn new(fuel: &'a std::cell::Cell<u32>) -> Self {
        Self {
            locals: FxHashMap::default(),
            given: Vec::new(),
            layout: None,
            return_ty: None,
            fuel,
        }
    }
}

fn match_value(
    body: &hir::Body,
    pat: hir::PatId,
    value: &Val,
    bindings: &mut FxHashMap<hir::LocalId, Val>,
    depth: u32,
) -> Option<bool> {
    if depth > 64 {
        return None;
    }
    match &body.pat(pat).kind {
        hir::PatKind::Wild => Some(true),
        hir::PatKind::Binding {
            mode: hir::BindingMode::Value { .. },
            local,
            sub,
        } => {
            if let Some(sub) = sub
                && !match_value(body, *sub, value, bindings, depth + 1)?
            {
                return Some(false);
            }
            bindings.insert(*local, value.clone());
            Some(true)
        }
        hir::PatKind::Lit(expr) => {
            let hir::ExprKind::Lit(literal) = &body.expr(*expr).kind else {
                return None;
            };
            let (bits, ty) = match *value {
                Val::ByteRef(byte) => (u128::from(byte), Ty::U8),
                Val::Bits(bits, ty) => (bits, ty),
                _ => return None,
            };
            let expected = match literal.kind {
                LitKind::Bool if ty == Ty::BOOL => u128::from(literal.symbol == urc_span::kw::True),
                LitKind::Byte if ty == Ty::U8 => {
                    u128::from(parse_char_lit(literal.symbol.as_str())?)
                }
                LitKind::Char if ty == Ty::CHAR => {
                    u128::from(parse_char_lit(literal.symbol.as_str())?)
                }
                LitKind::Integer if ty.is_integral() && lit_ty(literal, ty) == ty => {
                    parse_int_lit(literal.symbol.as_str())?
                }
                _ => return None,
            };
            Some(bits == expected)
        }
        hir::PatKind::Tuple { pats, rest: None } => {
            if pats.is_empty() && matches!(value, Val::Bits(0, Ty::UNIT)) {
                return Some(true);
            }
            let Val::Tuple(values) = value else {
                return None;
            };
            if pats.len() != values.len() {
                return None;
            }
            for (&pat, value) in pats.iter().zip(values) {
                if !match_value(body, pat, value, bindings, depth + 1)? {
                    return Some(false);
                }
            }
            Some(true)
        }
        hir::PatKind::Slice {
            before,
            rest,
            after,
            has_rest,
        } => {
            let Val::Bytes(bytes, LitKind::ByteStr | LitKind::ByteStrRaw(_)) = value else {
                return None;
            };
            let fixed = before.len() + after.len();
            let slice = bytes.as_bytes();
            if slice.len() < fixed || (!has_rest && slice.len() != fixed) {
                return Some(false);
            }
            let prefix = &slice[..before.len()];
            let suffix = &slice[slice.len() - after.len()..];
            for (&pat, &byte) in before.iter().zip(prefix).chain(after.iter().zip(suffix)) {
                if !match_value(body, pat, &Val::ByteRef(byte), bindings, depth + 1)? {
                    return Some(false);
                }
            }
            if let Some(rest) = rest {
                let remainder =
                    Val::Bytes(bytes.middle(before.len(), after.len()), LitKind::ByteStr);
                return match_value(body, *rest, &remainder, bindings, depth + 1);
            }
            Some(true)
        }
        _ => None,
    }
}

fn untyped_integer(body: &hir::Body, expr: hir::ExprId) -> bool {
    matches!(&body.expr(expr).kind, hir::ExprKind::Lit(lit)
        if lit.kind == LitKind::Integer && lit.suffix == urc_span::kw::Empty)
}

fn mask(v: u128, ty: Ty, pointer_width: u32) -> u128 {
    let bits = int_bits(ty, pointer_width);
    if bits >= 128 {
        v
    } else {
        v & ((1u128 << bits) - 1)
    }
}

pub fn int_bits(ty: Ty, pointer_width: u32) -> u32 {
    use urc_hir::{IntTy, UintTy};
    match *ty.kind() {
        TyKind::Bool => 1,
        TyKind::Char => 32,
        TyKind::Int(IntTy::I8) | TyKind::Uint(UintTy::U8) => 8,
        TyKind::Int(IntTy::I16) | TyKind::Uint(UintTy::U16) => 16,
        TyKind::Int(IntTy::I32) | TyKind::Uint(UintTy::U32) => 32,
        TyKind::Int(IntTy::I64) | TyKind::Uint(UintTy::U64) => 64,
        TyKind::Int(IntTy::I128) | TyKind::Uint(UintTy::U128) => 128,
        TyKind::Int(IntTy::Isize) | TyKind::Uint(UintTy::Usize) => pointer_width,
        _ => 128,
    }
}

/// Sign-extends `bits` of a signed type to 128 bits.
pub fn sext(v: u128, ty: Ty, pointer_width: u32) -> i128 {
    let bits = int_bits(ty, pointer_width);
    if bits >= 128 {
        return v as i128;
    }
    let shift = 128 - bits;
    ((v << shift) as i128) >> shift
}

/// Scalar operations shared with native aggregate constant evaluation.
pub fn eval_binary_bits(op: BinOpKind, a: u128, ty: Ty, c: u128, pw: u32) -> Option<(u128, Ty)> {
    if ty.is_float() {
        let bits = eval_float_binary(op, ty, a, c)?;
        let output = if matches!(
            op,
            BinOpKind::Eq
                | BinOpKind::Ne
                | BinOpKind::Lt
                | BinOpKind::Le
                | BinOpKind::Gt
                | BinOpKind::Ge
        ) {
            Ty::BOOL
        } else {
            ty
        };
        return Some((bits, output));
    }
    if !ty.is_integral() && ty != Ty::BOOL && ty != Ty::CHAR {
        return None;
    }
    let op = &op;
    let signed = ty.is_signed();
    let (sa, sc) = (sext(a, ty, pw), sext(c, ty, pw));
    let v = match op {
        BinOpKind::Add => a.wrapping_add(c),
        BinOpKind::Sub => a.wrapping_sub(c),
        BinOpKind::Mul => a.wrapping_mul(c),
        BinOpKind::Div if c == 0 => return None,
        BinOpKind::Div => {
            if signed {
                sa.wrapping_div(sc) as u128
            } else {
                a / c
            }
        }
        BinOpKind::Rem if c == 0 => return None,
        BinOpKind::Rem => {
            if signed {
                sa.wrapping_rem(sc) as u128
            } else {
                a % c
            }
        }
        BinOpKind::BitAnd | BinOpKind::And => a & c,
        BinOpKind::BitOr | BinOpKind::Or => a | c,
        BinOpKind::BitXor => a ^ c,
        BinOpKind::Shl => a.checked_shl(c as u32)?,
        BinOpKind::Shr => {
            if signed {
                (sa >> (c as u32).min(127)) as u128
            } else {
                a.checked_shr(c as u32)?
            }
        }
        BinOpKind::Eq => return Some(((a == c) as u128, Ty::BOOL)),
        BinOpKind::Ne => return Some(((a != c) as u128, Ty::BOOL)),
        BinOpKind::Lt => {
            return Some(((if signed { sa < sc } else { a < c }) as u128, Ty::BOOL));
        }
        BinOpKind::Le => {
            return Some(((if signed { sa <= sc } else { a <= c }) as u128, Ty::BOOL));
        }
        BinOpKind::Gt => {
            return Some(((if signed { sa > sc } else { a > c }) as u128, Ty::BOOL));
        }
        BinOpKind::Ge => {
            return Some(((if signed { sa >= sc } else { a >= c }) as u128, Ty::BOOL));
        }
    };
    Some((mask(v, ty, pw), ty))
}

impl TyCtxt<'_> {
    /// Plain integer-array constant bytes for native code generation.
    pub fn const_array_data(
        &self,
        body: BodyId,
        element: Ty,
        args: Args,
        element_size: u64,
    ) -> Option<Vec<u8>> {
        if !element.is_integral() || element_size == 0 || element_size > 16 {
            return None;
        }
        let b = self.hir.body(body);
        let elements = match &b.expr(b.value).kind {
            hir::ExprKind::Array(items) => items,
            hir::ExprKind::Block(block, _) if block.stmts.is_empty() => {
                match &b.expr(block.tail?).kind {
                    hir::ExprKind::Array(items) => items,
                    _ => return None,
                }
            }
            _ => return None,
        };
        let mut bytes = Vec::with_capacity(elements.len().checked_mul(element_size as usize)?);
        for &expr in elements {
            let Val::Bits(bits, _) = self.eval(b, expr, element, args, 0)? else {
                return None;
            };
            bytes.extend_from_slice(&bits.to_le_bytes()[..element_size as usize]);
        }
        Some(bytes)
    }

    /// Literal byte data used by static tables and byte-string constants.
    pub fn const_byte_data(&self, body: BodyId) -> Option<Vec<u8>> {
        let b = self.hir.body(body);
        self.byte_data(b, b.value, 0)
    }

    pub fn const_byte_expr(&self, body: BodyId, expr: hir::ExprId) -> Option<Vec<u8>> {
        self.byte_data(self.hir.body(body), expr, 0)
    }

    /// Evaluate a scalar subexpression using the native evaluator's local values.
    pub fn eval_const_expr_with_layout(
        &self,
        body: BodyId,
        expr: hir::ExprId,
        ty: Ty,
        args: Args,
        locals: &[(hir::LocalId, Const)],
        layout: ConstLayout<'_>,
    ) -> Option<u128> {
        let fuel = std::cell::Cell::new(EARLY_CONST_FUEL);
        let mut context = EvalContext {
            layout: Some(layout),
            ..EvalContext::new(&fuel)
        };
        for &(local, value) in locals {
            context
                .locals
                .insert(local, Val::Bits(value.try_to_bits()?, value.ty()));
            context.given.push(local);
        }
        match self.eval_in(&mut context, self.hir.body(body), expr, ty, args, 0)? {
            Val::Bits(value, _) => Some(mask(value, ty, self.pointer_width)),
            _ => None,
        }
    }

    pub(crate) fn byte_literal(&self, body: &hir::Body, expr: hir::ExprId) -> Option<Vec<u8>> {
        self.byte_data(body, expr, 0)
    }

    fn byte_data(&self, b: &hir::Body, e: hir::ExprId, depth: u32) -> Option<Vec<u8>> {
        if depth > 64 {
            return None;
        }
        match &b.expr(e).kind {
            hir::ExprKind::Lit(l) => match l.kind {
                LitKind::ByteStrRaw(_) | LitKind::StrRaw(_) => {
                    Some(l.symbol.as_str().as_bytes().to_vec())
                }
                LitKind::ByteStr => {
                    let mut out = Vec::new();
                    let mut chars = l.symbol.as_str().chars();
                    while let Some(c) = chars.next() {
                        if c != '\\' {
                            out.push(u8::try_from(c as u32).ok()?);
                            continue;
                        }
                        out.push(match chars.next()? {
                            'n' => b'\n',
                            'r' => b'\r',
                            't' => b'\t',
                            '0' => 0,
                            '\\' => b'\\',
                            '\'' => b'\'',
                            '"' => b'"',
                            'x' => u8::from_str_radix(
                                &[chars.next()?, chars.next()?].iter().collect::<String>(),
                                16,
                            )
                            .ok()?,
                            '\n' => {
                                while chars.clone().next().is_some_and(|c| is_skipped_space(c)) {
                                    chars.next();
                                }
                                continue;
                            }
                            _ => return None,
                        });
                    }
                    Some(out)
                }
                LitKind::Str => Some(urc_resolve_unescape(l.symbol.as_str())?.into_bytes()),
                _ => None,
            },
            hir::ExprKind::AddrOf(_, _, e) | hir::ExprKind::Unary(UnOp::Deref, e) => {
                self.byte_data(b, *e, depth + 1)
            }
            hir::ExprKind::Block(block, _) if block.stmts.is_empty() => {
                self.byte_data(b, block.tail?, depth + 1)
            }
            hir::ExprKind::Array(elements) => elements
                .iter()
                .map(|&e| {
                    let Val::Bits(value, _) = self.eval(b, e, Ty::U8, Args::EMPTY, depth + 1)?
                    else {
                        return None;
                    };
                    u8::try_from(value).ok()
                })
                .collect(),
            hir::ExprKind::MethodCall {
                segment,
                receiver,
                args,
            } if args.is_empty() => match segment.ident.name.as_str() {
                "as_ascii" => {
                    let bytes = self.byte_data(b, *receiver, depth + 1)?;
                    bytes.is_ascii().then_some(bytes)
                }
                "unwrap"
                    if matches!(&b.expr(*receiver).kind,
                        hir::ExprKind::MethodCall { segment, args, .. }
                        if segment.ident.name.as_str() == "as_ascii" && args.is_empty()) =>
                {
                    self.byte_data(b, *receiver, depth + 1)
                }
                _ => None,
            },
            hir::ExprKind::Path(hir::QPath::Resolved(_, path)) => {
                let Res::Def(_, d) = path.res else {
                    return None;
                };
                let item = self.hir.get_item(d)?;
                let body = match item.kind {
                    hir::ItemKind::Const { body: Some(b), .. }
                    | hir::ItemKind::Static { body: Some(b), .. } => b,
                    _ => return None,
                };
                let b = self.hir.body(body);
                self.byte_data(b, b.value, depth + 1)
            }
            _ => None,
        }
    }
    /// The discriminants of an enum's variants as numbers, if all can be computed. After the
    /// first that has no value left, `None`.
    pub(crate) fn discriminants(
        &self,
        def: DefId,
        variants: &[hir::Variant],
        repr: Ty,
    ) -> Option<Vec<Option<i128>>> {
        debug_assert_eq!(self.hir.parent(variants.first()?.def), Some(def));
        let number = |bits: u128| {
            if repr.is_signed() {
                sext(bits, repr, self.pointer_width)
            } else {
                mask(bits, repr, self.pointer_width) as i128
            }
        };
        let mut out = Vec::with_capacity(variants.len());
        let mut previous: Option<i128> = None;
        for variant in variants {
            let value = match (variant.discr, previous) {
                (Some(discriminant), _) => {
                    let body = self.hir.body(discriminant);
                    let Val::Bits(value, _) = self.eval(body, body.value, repr, Args::EMPTY, 0)?
                    else {
                        return None;
                    };
                    number(value)
                }
                (None, None) => 0,
                (None, Some(previous)) => {
                    let next = previous.wrapping_add(1);
                    if number(next as u128) != next {
                        out.push(None);
                        return Some(out);
                    }
                    next
                }
            };
            previous = Some(value);
            out.push(Some(value));
        }
        Some(out)
    }

    /// The least number of an integer type.
    pub(crate) fn least_value(&self, ty: Ty) -> i128 {
        if !ty.is_signed() {
            return 0;
        }
        let ones = mask(u128::MAX, ty, self.pointer_width);
        sext(ones ^ (ones >> 1), ty, self.pointer_width)
    }

    pub(crate) fn eval_unit_variant_discriminant(
        &self,
        variant: DefId,
        depth: u32,
    ) -> Option<u128> {
        let item = self.hir.get_item(self.hir.parent(variant)?)?;
        let hir::ItemKind::Enum { variants, .. } = &item.kind else {
            return None;
        };
        if variants
            .iter()
            .any(|variant| variant.data.kind != hir::CtorShape::Unit)
        {
            return None;
        }
        let repr = item
            .attrs
            .repr
            .int
            .map_or(Ty::ISIZE, crate::lower_ty::prim_ty);
        let mut bits = 0;
        for current in variants {
            if let Some(discriminant) = current.discr {
                let body = self.hir.body(discriminant);
                let Val::Bits(value, _) = self.eval(body, body.value, repr, Args::EMPTY, depth)?
                else {
                    return None;
                };
                bits = mask(value, repr, self.pointer_width);
            }
            if current.def == variant {
                return Some(if repr.is_signed() {
                    sext(bits, repr, self.pointer_width) as u128
                } else {
                    bits
                });
            }
            bits = mask(bits.wrapping_add(1), repr, self.pointer_width);
        }
        None
    }

    /// A constant of a fieldless enum: its discriminant. What selects impls and names types
    /// must have one form, so `{ Side::A }` and a constant that is `Side::A` are equal.
    fn enum_const(
        &self,
        body: &hir::Body,
        expr: hir::ExprId,
        ty: Ty,
        args: Args,
        depth: u32,
    ) -> Option<Const> {
        let TyKind::Adt(def, _) = *ty.kind() else {
            return None;
        };
        if depth > 32 || !self.adt_def(def).is_enum() {
            return None;
        }
        let path = match &body.expr(expr).kind {
            hir::ExprKind::Block(block, None) if block.stmts.is_empty() => {
                return self.enum_const(body, block.tail?, ty, args, depth + 1);
            }
            hir::ExprKind::ConstBlock(expr) => {
                return self.enum_const(body, *expr, ty, args, depth + 1);
            }
            hir::ExprKind::Path(path) => path,
            _ => return None,
        };
        let item = match path {
            hir::QPath::Resolved(_, path) => match path.res {
                Res::Def(DefKind::Ctor(CtorOf::Variant, hir::CtorKind::Const), variant) => variant,
                Res::Def(DefKind::Const, item) => item,
                _ => return None,
            },
            // `Self::A`, or an alias of the enum: a variant comes before associated items.
            hir::QPath::TypeRelative(base, segment) => {
                let base = TyLowerer::with_infer(self, body.owner, &|_| Ty::ERROR, &Const::error)
                    .lower(base)
                    .subst(args);
                if base != ty {
                    return None;
                }
                self.adt_def(def)
                    .variants
                    .iter()
                    .find(|variant| self.hir.name(variant.def) == segment.ident.name)?
                    .def
            }
            _ => return None,
        };
        if self.hir.parent(item) == Some(def) {
            let bits = self.eval_unit_variant_discriminant(item, depth + 1)?;
            return Some(Const::new(ty, ConstKind::Value(bits)));
        }
        let hir::ItemKind::Const {
            body: Some(value), ..
        } = &self.hir.get_item(item)?.kind
        else {
            return None;
        };
        if self.type_of(item) != ty {
            return None;
        }
        let value = self.hir.body(*value);
        self.enum_const(value, value.value, ty, Args::EMPTY, depth + 1)
    }

    fn const_array_len(&self, body: &hir::Body, def: DefId) -> Option<u128> {
        if !self.identity_args(def).is_empty() {
            return None;
        }
        let array = self.type_of(def);
        let TyKind::Array(_, len) = *array.kind() else {
            return None;
        };
        // Array-to-slice adjustment comes after trait methods on the array.
        // Leave those calls to the normal type checker and MIR evaluator.
        let name = urc_span::Symbol::intern("len");
        let has_trait_len = |scope| {
            self.hir.traits_in_scope.get(&scope).is_some_and(|traits| {
                traits.iter().any(|&trait_| {
                    if self.assoc_item(trait_, name, true).is_none() {
                        return false;
                    }
                    let infcx = crate::infer::InferCtxt::new(self);
                    let env = crate::traits::ParamEnv::empty();
                    let solver =
                        crate::traits::Solver::new(self, &infcx, &env, &crate::traits::NoClosures);
                    [
                        array,
                        Ty::reference(array, hir::Mutability::Not),
                        Ty::reference(array, hir::Mutability::Mut),
                    ]
                    .into_iter()
                    .any(|receiver| {
                        infcx.probe(|| {
                            let args = solver.fresh_args(trait_);
                            let tr = TraitRef::new(trait_, args);
                            infcx.unify(tr.self_ty(), receiver).is_ok()
                                && solver.evaluate(Predicate::Trait(tr))
                                    != crate::traits::Eval::Fails
                        })
                    })
                })
            })
        };
        if has_trait_len(body.scope)
            || body.exprs.iter().any(|expr| {
                matches!(&expr.kind, hir::ExprKind::Block(block, _) if block.scope.is_some_and(has_trait_len))
            })
        {
            return None;
        }
        // The type says it. A value that doesn't match is reported where it's defined.
        len.try_to_bits()
    }

    fn const_slice_len(
        &self,
        context: &mut EvalContext<'_>,
        def: DefId,
        slice_ref: Ty,
        depth: u32,
    ) -> Option<u128> {
        if depth > 64 || !self.identity_args(def).is_empty() || self.type_of(def) != slice_ref {
            return None;
        }
        let TyKind::Ref(slice, hir::Mutability::Not) = *slice_ref.kind() else {
            return None;
        };
        let TyKind::Slice(element) = *slice.kind() else {
            return None;
        };
        let hir::ItemKind::Const {
            body: Some(initializer),
            ..
        } = self.hir.get_item(def)?.kind
        else {
            return None;
        };
        let body = self.hir.body(initializer);
        match &body.expr(body.value).kind {
            hir::ExprKind::Path(hir::QPath::Resolved(None, path)) => {
                let Res::Def(DefKind::Const, next) = path.res else {
                    return None;
                };
                self.const_slice_len(context, next, slice_ref, depth + 1)
            }
            hir::ExprKind::AddrOf(hir::BorrowKind::Ref, hir::Mutability::Not, array) => {
                self.const_array_literal_len(context, body, *array, element, depth)
            }
            _ => None,
        }
    }

    fn const_array_literal_len(
        &self,
        context: &EvalContext<'_>,
        body: &hir::Body,
        array: hir::ExprId,
        element: Ty,
        depth: u32,
    ) -> Option<u128> {
        let hir::ExprKind::Array(elements) = &body.expr(array).kind else {
            return None;
        };
        // A length query must still validate construction of the array.
        let mut initializer_context = EvalContext {
            layout: context.layout,
            ..EvalContext::new(context.fuel)
        };
        for &value in elements {
            if let TyKind::Adt(adt, _) = *element.kind()
                && let hir::ExprKind::Path(hir::QPath::Resolved(None, path)) =
                    &body.expr(value).kind
                && let Res::Def(DefKind::Ctor(CtorOf::Variant, hir::CtorKind::Const), variant) =
                    path.res
                && self.hir.parent(variant) == Some(adt)
                && self
                    .eval_unit_variant_discriminant(variant, depth + 1)
                    .is_some()
            {
                continue;
            }
            if self
                .eval_in(
                    &mut initializer_context,
                    body,
                    value,
                    element,
                    Args::EMPTY,
                    depth + 1,
                )?
                .is_control_flow()
            {
                return None;
            }
        }
        Some(elements.len() as u128)
    }

    // Only select closed inherent members here. Generic or ambiguous paths
    // need the ordinary type checker to resolve their obligations.
    fn closed_inherent_member(
        &self,
        owner: DefId,
        base: Ty,
        name: urc_span::Symbol,
        kind: DefKind,
    ) -> Option<DefId> {
        let shape = crate::collect::simplify(base)?;
        let mut members = self.inherent_impls(shape, name).filter_map(|imp| {
            let item = self.assoc_item(imp, name, true)?;
            (self.hir.def_kind(item) == kind && self.type_of(imp) == base).then_some(item)
        });
        let member = members.next()?;
        (self.identity_args(member).is_empty()
            && members.next().is_none()
            && self.hir.missing_feature(owner, member).is_none())
        .then_some(member)
    }

    /// The inherent associated constant `base::name` as `owner` sees it, and the arguments
    /// of its impl. The outer `None`: which one it is can't be told yet.
    #[allow(clippy::option_option)]
    fn inherent_const(
        &self,
        owner: DefId,
        base: Ty,
        name: urc_span::Symbol,
    ) -> Option<Option<(DefId, Args)>> {
        use crate::traits::{Eval, NoClosures, ParamEnv, Solver};
        let shape = crate::collect::simplify(base)?;
        for imp in self.inherent_impls(shape, name) {
            let Some(item) = self.assoc_item(imp, name, true) else {
                continue;
            };
            if self.hir.def_kind(item) != DefKind::AssocConst {
                continue;
            }
            // A trait's constant goes before it, if there is one.
            if self.hir.missing_feature(owner, item).is_some() {
                return None;
            }
            if self.identity_args(imp).is_empty() && self.type_of(imp) == base {
                return Some(Some((item, Args::EMPTY)));
            }
            let infcx = crate::infer::InferCtxt::new(self);
            let env = if base.has_params() {
                ParamEnv::try_for_item(self, owner)?
            } else {
                std::sync::Arc::new(ParamEnv::empty())
            };
            let solver = Solver::new(self, &infcx, &env, &NoClosures);
            let args = solver.fresh_args(imp);
            let mut pending = Vec::new();
            let receiver = solver.normalize(self.type_of(imp).subst(args), &mut pending);
            if infcx.unify(receiver, base).is_err() {
                continue;
            }
            let bounds = self.predicates_of(imp);
            pending.extend(bounds.iter().map(|bound| bound.subst(args)));
            if pending.iter().any(|&p| solver.evaluate(p) == Eval::Fails) {
                continue;
            }
            solver.solve_now(pending);
            let args = infcx.resolve_args(args);
            return (!args.has_infer()).then_some(Some((item, args)));
        }
        Some(None)
    }

    /// The constant that `member` of the trait `trait_def` is for `self_ty`: its impl's,
    /// or the trait's default. Nothing while that can't be told, as for a parameter.
    fn trait_const(
        &self,
        owner: DefId,
        trait_def: DefId,
        member: DefId,
        self_ty: Ty,
    ) -> Option<(DefId, Args)> {
        use crate::traits::{Eval, NoClosures, ParamEnv, SelectResult, SelectionKind, Solver};
        if self.identity_args(trait_def).len() != 1
            || self.hir.def_kind(member) != DefKind::AssocConst
            || self_ty.has_infer()
            || self_ty.has_params()
        {
            return None;
        }
        let infcx = crate::infer::InferCtxt::new(self);
        let env = ParamEnv::try_for_item(self, owner)?;
        let solver = Solver::new(self, &infcx, &env, &NoClosures);
        let trait_args = Args::from_tys(&[self_ty]);
        let tr = TraitRef::new(trait_def, trait_args);
        if solver.evaluate(Predicate::Trait(tr)) != Eval::Holds {
            return None;
        }
        let SelectResult::Ok(selection) = solver.select(tr) else {
            return None;
        };
        let SelectionKind::Impl { def, args } = selection.kind else {
            return None;
        };
        solver.solve_now(selection.nested);
        let impl_args = infcx.resolve_args(args);
        if impl_args.has_infer() {
            return None;
        }
        let name = self.hir.item(member).name;
        Some(
            solver
                .impl_item(def, impl_args, name, true)
                .unwrap_or((member, trait_args)),
        )
    }

    fn const_size_of(&self, ty: Ty, depth: u32) -> Option<u128> {
        if depth > 64 {
            return None;
        }
        let ty = if ty.has_aliases() && !ty.has_params() && !ty.has_infer() {
            use crate::traits::{NoClosures, ParamEnv, Solver};
            let infcx = crate::infer::InferCtxt::new(self);
            let env = ParamEnv::empty();
            let solver = Solver::new(self, &infcx, &env, &NoClosures);
            let mut pending = Vec::new();
            let ty = solver.normalize(ty, &mut pending);
            if !pending.is_empty() || ty.has_infer() {
                return None;
            }
            ty
        } else {
            ty
        };
        let bytes = match *ty.kind() {
            TyKind::Bool | TyKind::Int(hir::IntTy::I8) | TyKind::Uint(hir::UintTy::U8) => 1,
            TyKind::Int(hir::IntTy::I16)
            | TyKind::Uint(hir::UintTy::U16)
            | TyKind::Float(hir::FloatTy::F16) => 2,
            TyKind::Char
            | TyKind::Int(hir::IntTy::I32)
            | TyKind::Uint(hir::UintTy::U32)
            | TyKind::Float(hir::FloatTy::F32) => 4,
            TyKind::Int(hir::IntTy::I64)
            | TyKind::Uint(hir::UintTy::U64)
            | TyKind::Float(hir::FloatTy::F64) => 8,
            TyKind::Int(hir::IntTy::I128)
            | TyKind::Uint(hir::UintTy::U128)
            | TyKind::Float(hir::FloatTy::F128) => 16,
            TyKind::Int(hir::IntTy::Isize)
            | TyKind::Uint(hir::UintTy::Usize)
            | TyKind::FnPtr(_) => (self.pointer_width / 8) as u128,
            TyKind::Ref(pointee, _) | TyKind::RawPtr(pointee, _) => {
                self.const_pointer_words(pointee)? * (self.pointer_width / 8) as u128
            }
            TyKind::Never => 0,
            TyKind::Tuple(ts) if ts.as_slice().is_empty() => 0,
            TyKind::Array(elem, len) => self
                .const_size_of(elem, depth + 1)?
                .checked_mul(len.try_to_bits()?)?,
            TyKind::Adt(def, args) => {
                let item = self.hir.get_item(def)?;
                if self.native_c_layout
                    && let Some((size, _)) = self.const_repr_layout(def, args, depth)
                {
                    return Some(size);
                }
                let hir::ItemKind::Struct { data, .. } = &item.kind else {
                    return None;
                };
                let repr = &item.attrs.repr;
                if !(repr.c || repr.transparent) || repr.packed.is_some() || repr.simd {
                    return None;
                }
                let [field] = data.fields.as_slice() else {
                    return None;
                };
                let ty = TyLowerer::new(self, def).lower(&field.ty).subst(args);
                let size = self.const_size_of(ty, depth + 1)?;
                // The field's size includes its own padding. Explicit
                // alignment can add trailing padding to the wrapper.
                let align = u128::from(repr.align.unwrap_or(1));
                if !align.is_power_of_two() {
                    return None;
                }
                size.checked_next_multiple_of(align)?
            }
            _ => return None,
        };
        Some(bytes)
    }

    fn const_pointer_words(&self, pointee: Ty) -> Option<u128> {
        match *self.pointee_tail(pointee)?.kind() {
            TyKind::Str | TyKind::Slice(_) | TyKind::Dynamic(_) => Some(2),
            TyKind::Param(..) | TyKind::Infer(_) | TyKind::Alias(..) | TyKind::Error => None,
            _ => Some(1),
        }
    }

    pub(crate) fn fieldless_enum_repr(&self, def: DefId) -> Option<Ty> {
        let item = self.hir.get_item(def)?;
        let repr = &item.attrs.repr;
        let hir::ItemKind::Enum { variants, .. } = &item.kind else {
            return None;
        };
        if variants.is_empty()
            || variants.iter().any(|v| v.data.kind != hir::CtorShape::Unit)
            || repr.c
            || repr.align.is_some()
            || repr.packed.is_some()
            || repr.transparent
            || repr.simd
        {
            return None;
        }
        let ty = crate::lower_ty::prim_ty(repr.int?);
        ty.is_integral().then_some(ty)
    }

    // Match MIR's C field placement, transparent wrappers, and default
    // structs whose size and alignment are independent of field order.
    pub(crate) fn const_repr_layout(
        &self,
        def: hir::DefId,
        args: Args,
        depth: u32,
    ) -> Option<(u128, u128)> {
        if depth > 64 {
            return None;
        }
        if let Some(tag) = self.fieldless_enum_repr(def) {
            return self.const_repr_field_layout(tag, depth + 1);
        }
        let item = self.hir.get_item(def)?;
        let repr = &item.attrs.repr;
        let unordered = *repr == hir::Repr::default();
        let data = match &item.kind {
            hir::ItemKind::Struct { data, .. } if repr.c || repr.transparent || unordered => data,
            hir::ItemKind::Union { data, .. } if repr.transparent => data,
            _ => return None,
        };
        if repr.simd {
            return None;
        }
        let mut size = 0u128;
        let mut align = u128::from(repr.align.unwrap_or(1));
        let mut common_field_align = None;
        let lowerer = TyLowerer::new(self, def);
        for field in &data.fields {
            let ty = lowerer.lower(&field.ty).subst(args);
            let (field_size, field_align) = self.const_repr_field_layout(ty, depth + 1)?;
            if unordered
                && (field_size, field_align) != (0, 1)
                && common_field_align
                    .replace(field_align)
                    .is_some_and(|a| a != field_align)
            {
                return None;
            }
            if repr.transparent && (field_size, field_align) != (0, 1) {
                if (size, align) != (0, 1) {
                    return None;
                }
                size = field_size;
                align = field_align;
                continue;
            }
            let field_align = repr
                .packed
                .map_or(field_align, |pack| field_align.min(u128::from(pack)));
            if !field_align.is_power_of_two() {
                return None;
            }
            size = size.checked_next_multiple_of(field_align)?;
            size = size.checked_add(field_size)?;
            align = align.max(field_align);
        }
        if !align.is_power_of_two() {
            return None;
        }
        let size = size.checked_next_multiple_of(align)?;
        let max_size = (1u128 << (self.pointer_width - 1)) - 1;
        (size <= max_size).then_some((size, align))
    }

    pub(crate) fn const_repr_field_layout(&self, ty: Ty, depth: u32) -> Option<(u128, u128)> {
        if depth > 64 {
            return None;
        }
        match *ty.kind() {
            TyKind::Adt(def, args) => self.const_repr_layout(def, args, depth),
            TyKind::Array(element, len) => {
                let (size, align) = self.const_repr_field_layout(element, depth + 1)?;
                Some((size.checked_mul(len.try_to_bits()?)?, align))
            }
            _ => Some((
                self.const_size_of(ty, depth)?,
                self.const_align_of(ty, depth)?,
            )),
        }
    }

    fn const_align_of(&self, ty: Ty, depth: u32) -> Option<u128> {
        if depth > 64 {
            return None;
        }
        let align = match *ty.kind() {
            TyKind::Bool | TyKind::Int(hir::IntTy::I8) | TyKind::Uint(hir::UintTy::U8) => 1,
            TyKind::Int(hir::IntTy::I16)
            | TyKind::Uint(hir::UintTy::U16)
            | TyKind::Float(hir::FloatTy::F16) => 2,
            TyKind::Char
            | TyKind::Int(hir::IntTy::I32)
            | TyKind::Uint(hir::UintTy::U32)
            | TyKind::Float(hir::FloatTy::F32) => 4,
            TyKind::Int(hir::IntTy::I64)
            | TyKind::Uint(hir::UintTy::U64)
            | TyKind::Float(hir::FloatTy::F64) => 8,
            TyKind::Int(hir::IntTy::I128)
            | TyKind::Uint(hir::UintTy::U128)
            | TyKind::Float(hir::FloatTy::F128) => 16,
            TyKind::Int(hir::IntTy::Isize)
            | TyKind::Uint(hir::UintTy::Usize)
            | TyKind::Ref(..)
            | TyKind::RawPtr(..)
            | TyKind::FnPtr(_) => (self.pointer_width / 8) as u128,
            TyKind::Never => 1,
            TyKind::Tuple(ts) if ts.as_slice().is_empty() => 1,
            TyKind::Array(elem, _) => self.const_align_of(elem, depth + 1)?,
            TyKind::Adt(def, args) if self.native_c_layout => {
                self.const_repr_layout(def, args, depth)?.1
            }
            _ => return None,
        };
        Some(align)
    }

    /// Reads a bool field of a closed struct constant without treating its
    /// aggregate representation as a scalar.
    pub(crate) fn const_bool_field(&self, value: Const, field: urc_span::Symbol) -> Option<bool> {
        let ConstKind::Unevaluated { body, args, .. } = value.kind() else {
            return None;
        };
        if args.has_params() || args.has_infer() {
            return None;
        }
        let body = self.hir.body(BodyId(body));
        self.const_bool_field_expr(body, body.value, value.ty(), field, args, 0)
    }

    fn const_bool_field_expr(
        &self,
        body: &hir::Body,
        expr: hir::ExprId,
        expected: Ty,
        field: urc_span::Symbol,
        args: Args,
        depth: u32,
    ) -> Option<bool> {
        if depth >= 64 {
            return None;
        }
        let next = match &body.expr(expr).kind {
            hir::ExprKind::Block(block, None) if block.stmts.is_empty() => {
                return self.const_bool_field_expr(
                    body,
                    block.tail?,
                    expected,
                    field,
                    args,
                    depth + 1,
                );
            }
            hir::ExprKind::ConstBlock(expr) => {
                return self.const_bool_field_expr(body, *expr, expected, field, args, depth + 1);
            }
            hir::ExprKind::Struct { fields, tail, .. } => {
                if let Some(value) = fields.iter().find(|value| value.name.name == field) {
                    return match self.eval(body, value.expr, Ty::BOOL, args, depth + 1)? {
                        Val::Bits(0, Ty::BOOL) => Some(false),
                        Val::Bits(1, Ty::BOOL) => Some(true),
                        _ => None,
                    };
                }
                let hir::StructTail::Base(base) = tail else {
                    return None;
                };
                return self.const_bool_field_expr(body, *base, expected, field, args, depth + 1);
            }
            hir::ExprKind::Path(hir::QPath::Resolved(_, path)) => match path.res {
                Res::Def(DefKind::Const | DefKind::AssocConst, def) => def,
                _ => return None,
            },
            hir::ExprKind::Path(hir::QPath::TypeRelative(base, segment)) => {
                let base = TyLowerer::in_body(self, body.owner).lower(base).subst(args);
                if base != expected {
                    return None;
                }
                let key = crate::collect::simplify(base)?;
                self.inherent_impls(key, segment.ident.name)
                    .into_iter()
                    .find_map(|imp| {
                        if !self.identity_args(imp).is_empty() || self.type_of(imp) != base {
                            return None;
                        }
                        self.assoc_item(imp, segment.ident.name, true)
                    })?
            }
            _ => return None,
        };
        if self.type_of(next) != expected || !self.identity_args(next).is_empty() {
            return None;
        }
        let hir::ItemKind::Const {
            body: Some(next), ..
        } = &self.hir.get_item(next)?.kind
        else {
            return None;
        };
        let next = self.hir.body(*next);
        self.const_bool_field_expr(next, next.value, expected, field, Args::EMPTY, depth + 1)
    }

    /// Evaluates a body as a constant of type `ty`. Generic or too complex: unevaluated.
    pub fn eval_const_body(&self, body: BodyId, ty: Ty, args: Args) -> Const {
        if body.index() >= self.first_body
            && self.hir.body(body).kind == hir::BodyKind::AnonConst
            && !(ty.has_errors() || ty.has_infer() || ty.has_params())
        {
            self.const_types.lock().unwrap().insert(body, ty);
        }
        let fuel = std::cell::Cell::new(EARLY_CONST_FUEL);
        self.eval_const_body_in(&EvalContext::new(&fuel), body, ty, args)
    }

    /// The value or parameter that `expr` is, in terms of the parameters of the body's owner.
    pub fn eval_const_argument(
        &self,
        body: &hir::Body,
        expr: hir::ExprId,
        ty: Ty,
    ) -> Option<Const> {
        match self.eval(body, expr, ty, self.identity_args(body.owner), 0)? {
            Val::Bits(bits, _) => Some(Const::new(
                ty,
                ConstKind::Value(mask(bits, ty, self.pointer_width)),
            )),
            Val::Param(param) => Some(param),
            _ => None,
        }
    }

    /// Native code generation supplies its target layout for const fn size/align queries.
    pub fn eval_const_body_with_layout(
        &self,
        body: BodyId,
        ty: Ty,
        args: Args,
        layout: ConstLayout<'_>,
    ) -> Const {
        let fuel = std::cell::Cell::new(EARLY_CONST_FUEL);
        self.eval_const_body_in(
            &EvalContext {
                layout: Some(layout),
                ..EvalContext::new(&fuel)
            },
            body,
            ty,
            args,
        )
    }

    /// Notes the value of a constant without parameters that was evaluated elsewhere.
    pub fn know_constant(&self, body: BodyId, ty: Ty, bits: u128) {
        if matches!(
            ty.kind(),
            TyKind::Int(_) | TyKind::Uint(_) | TyKind::Bool | TyKind::Char
        ) {
            let value = Const::new(ty, ConstKind::Value(mask(bits, ty, self.pointer_width)));
            let mut values = self.const_values.write().unwrap();
            for with_layout in [false, true] {
                values
                    .entry((body, ty, Args::EMPTY, with_layout))
                    .or_insert(value);
            }
        }
    }

    /// The value of a constant that needs the MIR interpreter.
    fn interpret_const(&self, body: BodyId, ty: Ty, args: Args) -> Option<Const> {
        let interpreter = self.interpreter.as_ref()?;
        let scalar = match *ty.kind() {
            TyKind::Int(_) | TyKind::Uint(_) | TyKind::Bool | TyKind::Char => true,
            TyKind::Adt(def, _) => {
                let adt = self.adt_def(def);
                adt.is_enum() && adt.variants.iter().all(|v| v.fields.is_empty())
            }
            _ => false,
        };
        if !scalar || args.has_infer() || ty.has_params() || self.dcx.has_errors() {
            return None;
        }
        let key = (body, ty, args);
        if self.failed_consts.read().unwrap().contains(&key) {
            return None;
        }
        if crate::QueryScope::active() {
            crate::CYCLES.set(crate::CYCLES.get() + 1);
            return None;
        }
        // Its own evaluation comes back here through the types it uses.
        let query = (self as *const Self as usize, body, ty, args, true);
        let entered = ACTIVE_CONSTS.with(|active| {
            let mut active = active.borrow_mut();
            let entered = active.len() < 64 && !active.contains(&query);
            if entered {
                active.push(query);
            }
            entered
        });
        if !entered {
            crate::CYCLES.set(crate::CYCLES.get() + 1);
            return None;
        }
        let cycles = crate::CYCLES.get();
        let bits = interpreter(self, body, ty, args);
        ACTIVE_CONSTS.with(|active| active.borrow_mut().pop());
        if bits.is_none() && crate::CYCLES.get() == cycles {
            self.failed_consts.write().unwrap().insert(key);
        }
        let value = mask(bits?, ty, self.pointer_width);
        Some(Const::new(ty, ConstKind::Value(value)))
    }

    fn eval_const_body_in(
        &self,
        context: &EvalContext<'_>,
        body: BodyId,
        ty: Ty,
        args: Args,
    ) -> Const {
        // A closed successful scalar is immutable for this crate and target.
        // Keep layout-assisted answers separate from the HIR-only fallback;
        // unresolved and cyclic evaluations must remain retryable.
        let cacheable =
            !args.has_infer() && !args.has_params() && !ty.has_infer() && !ty.has_params();
        let key = (body, ty, args, context.layout.is_some());
        if cacheable && let Some(value) = self.const_values.read().unwrap().get(&key).copied() {
            return value;
        }
        let mut context = EvalContext {
            layout: context.layout,
            ..EvalContext::new(context.fuel)
        };
        let b = self.hir.body(body);
        let owner = b.owner;
        // A recursive associated constant can reuse the same body for
        // different types, such as a type-level integer built from smaller
        // integers. Only identical instantiations form a cycle.
        let query = (
            self as *const Self as usize,
            body,
            ty,
            args,
            context.layout.is_some(),
        );
        let entered = ACTIVE_CONSTS.with(|active| {
            let mut active = active.borrow_mut();
            if active.len() >= 64 || active.contains(&query) {
                return false;
            }
            active.push(query);
            true
        });
        let r = if entered {
            let result = self.eval_in(&mut context, b, b.value, ty, args, 0);
            ACTIVE_CONSTS.with(|active| active.borrow_mut().pop());
            result
        } else {
            None
        };
        match r {
            Some(Val::Bits(v, _)) => {
                let value = Const::new(ty, ConstKind::Value(mask(v, ty, self.pointer_width)));
                if cacheable {
                    self.const_values.write().unwrap().insert(key, value);
                }
                value
            }
            Some(Val::Param(c)) => c,
            _ if let Some(value) = self.enum_const(b, b.value, ty, args, 0) => value,
            _ if entered && let Some(value) = self.interpret_const(body, ty, args) => {
                if cacheable {
                    self.const_values.write().unwrap().insert(key, value);
                }
                value
            }
            _ => Const::new(
                ty,
                ConstKind::Unevaluated {
                    def: owner,
                    body: body.0,
                    args,
                },
            ),
        }
    }

    fn eval(
        &self,
        b: &hir::Body,
        e: hir::ExprId,
        expected: Ty,
        args: Args,
        depth: u32,
    ) -> Option<Val> {
        let fuel = std::cell::Cell::new(EARLY_CONST_FUEL);
        self.eval_in(&mut EvalContext::new(&fuel), b, e, expected, args, depth)
    }

    fn eval_block(
        &self,
        context: &mut EvalContext<'_>,
        body: &hir::Body,
        block: &hir::Block,
        expected: Ty,
        args: Args,
        depth: u32,
    ) -> Option<Val> {
        for statement in &block.stmts {
            match &statement.kind {
                hir::StmtKind::Let {
                    pat,
                    ty,
                    init: Some(init),
                    els: None,
                    ..
                } => {
                    let ty = match ty {
                        Some(ty) => {
                            let ty = TyLowerer::in_body(self, body.owner).lower(ty).subst(args);
                            if ty.has_errors() {
                                return None;
                            }
                            ty
                        }
                        None if untyped_integer(body, *init) => return None,
                        None => Ty::ERROR,
                    };
                    let value = self.eval_in(context, body, *init, ty, args, depth + 1)?;
                    if value.is_control_flow() {
                        return Some(value);
                    }
                    if !match_value(body, *pat, &value, &mut context.locals, depth + 1)? {
                        return None;
                    }
                }
                hir::StmtKind::Expr(expr) => {
                    let value = self.eval_in(context, body, *expr, Ty::UNIT, args, depth + 1)?;
                    if value.is_control_flow() {
                        return Some(value);
                    }
                }
                _ => return None,
            }
        }
        match block.tail {
            Some(tail) => self.eval_in(context, body, tail, expected, args, depth + 1),
            None => Some(Val::Bits(0, Ty::UNIT)),
        }
    }

    fn eval_closed_call(
        &self,
        context: &mut EvalContext<'_>,
        b: &hir::Body,
        call_args: &[hir::ExprId],
        args: Args,
        callee: crate::typeck::Callee,
        depth: u32,
    ) -> Option<Val> {
        let crate::typeck::Callee {
            def,
            args: call_args_ty,
        } = callee;
        let hir::ItemKind::Fn(function) = &self.hir.get_item(def)?.kind else {
            return None;
        };
        if !function.sig.is_const {
            return None;
        }
        let fn_body = self.hir.body(function.body?);
        let sig = self.fn_sig(def).subst(call_args_ty);
        if call_args.len() != sig.inputs().len() || fn_body.params.len() != call_args.len() {
            return None;
        }
        let mut call = EvalContext {
            locals: FxHashMap::default(),
            given: Vec::new(),
            layout: context.layout,
            return_ty: Some(sig.output()),
            fuel: context.fuel,
        };
        for ((&argument, &param), &ty) in call_args.iter().zip(&fn_body.params).zip(sig.inputs()) {
            let value = self.eval_in(context, b, argument, ty, args, depth + 1)?;
            if value.is_control_flow() {
                return Some(value);
            }
            if !match_value(fn_body, param, &value, &mut call.locals, depth + 1)? {
                return None;
            }
        }
        match self.eval_in(
            &mut call,
            fn_body,
            fn_body.value,
            sig.output(),
            call_args_ty,
            depth + 1,
        )? {
            Val::Return(value) => Some(*value),
            Val::Break(..) => None,
            value => Some(value),
        }
    }

    fn eval_in(
        &self,
        context: &mut EvalContext<'_>,
        b: &hir::Body,
        e: hir::ExprId,
        expected: Ty,
        args: Args,
        depth: u32,
    ) -> Option<Val> {
        if depth > 64 || context.fuel.get() == 0 {
            return None;
        }
        context.fuel.set(context.fuel.get() - 1);
        let pw = self.pointer_width;
        let expr = b.expr(e);
        match &expr.kind {
            hir::ExprKind::Struct {
                path: hir::QPath::Resolved(_, path),
                fields,
                tail: hir::StructTail::None,
            } => {
                let TyKind::Adt(def, type_args) = *expected.kind() else {
                    return None;
                };
                let matches_struct = match path.res {
                    Res::Def(DefKind::Struct | DefKind::Ctor(CtorOf::Struct, _), id) => id == def,
                    Res::SelfCtor(imp) | Res::SelfTyAlias { alias_to: imp } => {
                        self.type_of(imp).subst(args) == expected
                    }
                    _ => false,
                };
                if !matches_struct {
                    return None;
                }
                let adt = self.adt_def(def);
                if !adt.is_struct() || fields.len() != adt.non_enum_variant().fields.len() {
                    return None;
                }
                for field in fields {
                    let ty = adt
                        .non_enum_variant()
                        .fields
                        .iter()
                        .find(|f| f.name == field.name.name)?
                        .ty
                        .subst(type_args);
                    let value = self.eval_in(context, b, field.expr, ty, args, depth + 1)?;
                    if value.is_control_flow() {
                        return Some(value);
                    }
                }
                Some(Val::Struct)
            }
            hir::ExprKind::Lit(l) => {
                if matches!(
                    l.kind,
                    LitKind::Str | LitKind::StrRaw(_) | LitKind::ByteStr | LitKind::ByteStrRaw(_)
                ) {
                    return Some(Val::Bytes(
                        ByteSlice::new(self.byte_data(b, e, depth + 1)?),
                        l.kind,
                    ));
                }
                let ty = lit_ty(l, expected);
                let v = if ty.is_float() {
                    parse_float_lit(l.symbol.as_str(), ty)?
                } else {
                    match l.kind {
                        LitKind::Integer => parse_int_lit(l.symbol.as_str())?,
                        LitKind::Bool => (l.symbol == urc_span::kw::True) as u128,
                        LitKind::Char => parse_char_lit(l.symbol.as_str())? as u128,
                        LitKind::Byte => parse_char_lit(l.symbol.as_str())? as u128,
                        _ => return None,
                    }
                };
                Some(Val::Bits(v, ty))
            }
            hir::ExprKind::Unary(op, inner) => {
                let value = self.eval_in(context, b, *inner, expected, args, depth + 1)?;
                if let Val::ByteRef(byte) = value
                    && *op == UnOp::Deref
                {
                    return Some(Val::Bits(u128::from(byte), Ty::U8));
                }
                let Val::Bits(v, ty) = value else { return None };
                if ty.is_float() {
                    let sign = match ty {
                        Ty::F32 => 31,
                        Ty::F64 => 63,
                        _ => return None,
                    };
                    return (*op == UnOp::Neg).then_some(Val::Bits(v ^ (1u128 << sign), ty));
                }
                Some(Val::Bits(
                    match op {
                        UnOp::Neg => mask(v.wrapping_neg(), ty, pw),
                        UnOp::Not if ty == Ty::BOOL => (v == 0) as u128,
                        UnOp::Not => mask(!v, ty, pw),
                        UnOp::Deref => return None,
                    },
                    ty,
                ))
            }
            hir::ExprKind::Binary(op, l, r) => {
                let Val::Bits(a, ty) = self.eval_in(context, b, *l, expected, args, depth + 1)?
                else {
                    return None;
                };
                if !ty.is_integral() && ty != Ty::BOOL && ty != Ty::CHAR && !ty.is_float() {
                    return None;
                }
                if (*op == BinOpKind::And && a == 0) || (*op == BinOpKind::Or && a != 0) {
                    return Some(Val::Bits((a != 0) as u128, Ty::BOOL));
                }
                let rhs_expected = if matches!(op, BinOpKind::Shl | BinOpKind::Shr) {
                    Ty::U32
                } else {
                    ty
                };
                let Val::Bits(c, _) =
                    self.eval_in(context, b, *r, rhs_expected, args, depth + 1)?
                else {
                    return None;
                };
                let (value, ty) = eval_binary_bits(*op, a, ty, c, pw)?;
                Some(Val::Bits(value, ty))
            }
            hir::ExprKind::Cast(inner, t) => {
                let target = if matches!(t.kind, hir::TyKind::Infer) {
                    if expected.is_integral() || expected == Ty::BOOL || expected == Ty::CHAR {
                        expected
                    } else {
                        Ty::USIZE
                    }
                } else {
                    TyLowerer::in_body(self, b.owner).lower(t).subst(args)
                };
                if target.is_integral()
                    && let hir::ExprKind::Path(hir::QPath::Resolved(_, path)) = &b.expr(*inner).kind
                    && let Res::Def(DefKind::Ctor(CtorOf::Variant, _), variant) = path.res
                {
                    let bits = self.eval_unit_variant_discriminant(variant, depth + 1)?;
                    return Some(Val::Bits(mask(bits, target, pw), target));
                }
                let Val::Bits(v, from) =
                    // Cast hints depend on the operand expression: a literal
                    // and a binary expression can infer different precisions.
                    // Leave unknown precision to typed MIR.
                    self.eval_in(context, b, *inner, Ty::ERROR, args, depth + 1)?
                else {
                    return None;
                };
                if target.is_float() || from.is_float() {
                    return Some(Val::Bits(cast_float_bits(v, from, target, pw)?, target));
                }
                if !(target.is_integral() || target == Ty::BOOL || target == Ty::CHAR) {
                    return None;
                }
                let v = if from.is_signed() {
                    sext(v, from, pw) as u128
                } else {
                    v
                };
                Some(Val::Bits(mask(v, target, pw), target))
            }
            hir::ExprKind::Block(block, None) => {
                self.eval_block(context, b, block, expected, args, depth + 1)
            }
            hir::ExprKind::Loop { body, id, .. } => loop {
                // Charge empty iterations too.
                if context.fuel.get() == 0 {
                    return None;
                }
                context.fuel.set(context.fuel.get() - 1);
                match self.eval_block(context, b, body, Ty::UNIT, args, depth + 1)? {
                    Val::Break(target, value) if target == *id => return Some(*value),
                    flow if flow.is_control_flow() => return Some(flow),
                    _ => {}
                }
            },
            hir::ExprKind::Break {
                target: Some(target),
                value: None,
            } => Some(Val::Break(*target, Box::new(Val::Bits(0, Ty::UNIT)))),
            hir::ExprKind::Return(value) => {
                let ty = context.return_ty?;
                let value = match value {
                    Some(expr) => self.eval_in(context, b, *expr, ty, args, depth + 1)?,
                    None => Val::Bits(0, Ty::UNIT),
                };
                if value.is_control_flow() {
                    Some(value)
                } else {
                    Some(Val::Return(Box::new(value)))
                }
            }
            hir::ExprKind::Assign(place, rhs) => {
                let hir::ExprKind::Path(hir::QPath::Resolved(_, path)) = &b.expr(*place).kind
                else {
                    return None;
                };
                let Res::Local(local) = path.res else {
                    return None;
                };
                let local = hir::LocalId(local);
                if context.given.contains(&local) {
                    return None;
                }
                let ty = match context.locals.get(&local)? {
                    Val::Bits(_, ty) => *ty,
                    _ => Ty::ERROR,
                };
                let value = self.eval_in(context, b, *rhs, ty, args, depth + 1)?;
                if value.is_control_flow() {
                    return Some(value);
                }
                context.locals.insert(local, value);
                Some(Val::Bits(0, Ty::UNIT))
            }
            hir::ExprKind::Match {
                scrutinee, arms, ..
            } => {
                let value = self.eval_in(context, b, *scrutinee, Ty::ERROR, args, depth + 1)?;
                if value.is_control_flow() {
                    return Some(value);
                }
                for arm in arms {
                    let mut bindings = FxHashMap::default();
                    if match_value(b, arm.pat, &value, &mut bindings, depth + 1)? {
                        if arm.guard.is_some() {
                            return None;
                        }
                        context.locals.extend(bindings);
                        return self.eval_in(context, b, arm.body, expected, args, depth + 1);
                    }
                }
                None
            }
            hir::ExprKind::If { cond, then, els } => {
                let Val::Bits(value, Ty::BOOL) =
                    self.eval_in(context, b, *cond, Ty::BOOL, args, depth + 1)?
                else {
                    return None;
                };
                if value != 0 {
                    self.eval_in(context, b, *then, expected, args, depth + 1)
                } else if let Some(els) = els {
                    self.eval_in(context, b, *els, expected, args, depth + 1)
                } else {
                    Some(Val::Bits(0, Ty::UNIT))
                }
            }
            hir::ExprKind::Tuple(elements) if elements.is_empty() => Some(Val::Bits(0, Ty::UNIT)),
            hir::ExprKind::Tuple(elements) => {
                let hints = match *expected.kind() {
                    TyKind::Tuple(types) => types.as_slice(),
                    _ => &[],
                };
                let mut values = Vec::with_capacity(elements.len());
                for (i, &element) in elements.iter().enumerate() {
                    let ty = hints.get(i).copied().unwrap_or(Ty::ERROR);
                    if ty.is_error() && untyped_integer(b, element) {
                        return None;
                    }
                    let value = self.eval_in(context, b, element, ty, args, depth + 1)?;
                    if value.is_control_flow() {
                        return Some(value);
                    }
                    values.push(value);
                }
                Some(Val::Tuple(values))
            }
            hir::ExprKind::Index(base, index, _) => {
                let Val::Bytes(bytes, LitKind::ByteStr | LitKind::ByteStrRaw(_)) =
                    self.eval_in(context, b, *base, Ty::ERROR, args, depth + 1)?
                else {
                    return None;
                };
                let Val::Bits(index, Ty::USIZE) =
                    self.eval_in(context, b, *index, Ty::USIZE, args, depth + 1)?
                else {
                    return None;
                };
                let byte = *bytes.as_bytes().get(usize::try_from(index).ok()?)?;
                Some(Val::Bits(u128::from(byte), Ty::U8))
            }
            hir::ExprKind::ConstBlock(inner) => {
                self.eval_in(context, b, *inner, expected, args, depth + 1)
            }
            hir::ExprKind::MethodCall {
                segment: seg,
                receiver,
                args: call_args,
            } => {
                let name = seg.ident.name.as_str();
                let value = self.eval_in(context, b, *receiver, Ty::ERROR, args, depth + 1);
                if call_args.is_empty() {
                    match (name, value.as_ref()) {
                        (
                            "as_bytes",
                            Some(Val::Bytes(bytes, LitKind::Str | LitKind::StrRaw(_))),
                        ) => {
                            return Some(Val::Bytes(bytes.clone(), LitKind::ByteStr));
                        }
                        ("len", Some(Val::Bytes(bytes, _))) => {
                            return Some(Val::Bits(bytes.as_bytes().len() as u128, Ty::USIZE));
                        }
                        ("is_empty", Some(Val::Bytes(bytes, _))) => {
                            return Some(Val::Bits(
                                u128::from(bytes.as_bytes().is_empty()),
                                Ty::BOOL,
                            ));
                        }
                        ("is_ascii_lowercase", Some(Val::ByteRef(byte))) => {
                            return Some(Val::Bits(
                                u128::from(byte.is_ascii_lowercase()),
                                Ty::BOOL,
                            ));
                        }
                        ("is_ascii_lowercase", Some(Val::Bits(byte, Ty::U8))) => {
                            let byte = u8::try_from(*byte).ok()?;
                            return Some(Val::Bits(
                                u128::from(byte.is_ascii_lowercase()),
                                Ty::BOOL,
                            ));
                        }
                        _ => {}
                    }
                }
                if name == "len" && call_args.is_empty() {
                    let len = if let hir::ExprKind::Path(hir::QPath::Resolved(None, path)) =
                        &b.expr(*receiver).kind
                        && let Res::Def(DefKind::Const, def) = path.res
                    {
                        let ty = self.type_of(def);
                        match *ty.kind() {
                            TyKind::Array(..) => self.const_array_len(b, def)?,
                            TyKind::Ref(slice, hir::Mutability::Not)
                                if matches!(slice.kind(), TyKind::Slice(..)) =>
                            {
                                self.const_slice_len(context, def, ty, depth + 1)
                                    .or_else(|| {
                                        self.byte_data(b, *receiver, depth + 1)
                                            .map(|bytes| bytes.len() as u128)
                                    })?
                            }
                            _ => self.byte_data(b, *receiver, depth + 1)?.len() as u128,
                        }
                    } else {
                        self.byte_data(b, *receiver, depth + 1)?.len() as u128
                    };
                    return Some(Val::Bits(len, Ty::USIZE));
                }
                let Val::Bits(value, ty) = value? else {
                    return None;
                };
                if matches!(seg.ident.name.as_str(), "div_ceil" | "div_floor") && ty.is_integral() {
                    let [divisor] = call_args.as_slice() else {
                        return None;
                    };
                    let Val::Bits(divisor, _) =
                        self.eval_in(context, b, *divisor, ty, args, depth + 1)?
                    else {
                        return None;
                    };
                    let ceil = seg.ident.name.as_str() == "div_ceil";
                    let value = if ty.is_signed() {
                        let a = sext(value, ty, pw);
                        let b = sext(divisor, ty, pw);
                        // Check the target's signed minimum, not just i128::MIN.
                        let width = int_bits(ty, pw);
                        let min = if width == 128 {
                            i128::MIN
                        } else {
                            -(1i128 << (width - 1))
                        };
                        if a == min && b == -1 {
                            return None;
                        }
                        let quotient = a.checked_div(b)?;
                        let remainder = a % b;
                        let result = if remainder != 0 && ((remainder > 0) == (b > 0)) == ceil {
                            if ceil {
                                quotient.checked_add(1)?
                            } else {
                                quotient.checked_sub(1)?
                            }
                        } else {
                            quotient
                        };
                        result as u128
                    } else {
                        let quotient = value.checked_div(divisor)?;
                        if ceil && value % divisor != 0 {
                            quotient.checked_add(1)?
                        } else {
                            quotient
                        }
                    };
                    return Some(Val::Bits(mask(value, ty, pw), ty));
                }
                if matches!(seg.ident.name.as_str(), "ilog" | "ilog10" | "ilog2")
                    && ty.is_integral()
                {
                    let base = match (seg.ident.name.as_str(), call_args.as_slice()) {
                        ("ilog", [base]) => {
                            let Val::Bits(base, _) =
                                self.eval_in(context, b, *base, ty, args, depth + 1)?
                            else {
                                return None;
                            };
                            base
                        }
                        ("ilog10", []) => 10,
                        ("ilog2", []) => 2,
                        _ => return None,
                    };
                    if value == 0 || base < 2 {
                        return None;
                    }
                    let (mut n, mut exponent) = (value, 0);
                    while n >= base {
                        n /= base;
                        exponent += 1;
                    }
                    return Some(Val::Bits(exponent, Ty::U32));
                }
                None
            }
            hir::ExprKind::Call(callee, call_args) => {
                if let hir::ExprKind::Path(hir::QPath::TypeRelative(base, seg)) =
                    &b.expr(*callee).kind
                {
                    if seg.ident.name.as_str() == "from_nanos"
                        && call_args.len() == 1
                        && matches!(expected.kind(), TyKind::Adt(def, _) if self.def_path(*def) == "core::time::Duration")
                    {
                        let ty = TyLowerer::in_body(self, b.owner).lower(base).subst(args);
                        if let TyKind::Adt(def, _) = *ty.kind()
                            && self.def_path(def) == "core::time::Duration"
                            && expected == ty
                            && let Some(Val::Bits(0, _)) =
                                self.eval_in(context, b, call_args[0], Ty::U64, args, depth + 1)
                        {
                            // Duration::from_nanos(0) contains zero seconds and
                            // zero subsecond nanoseconds, both with valid niches.
                            return Some(Val::Bits(0, ty));
                        }
                    }
                    if seg.ident.name.as_str() == "new_unchecked"
                        && call_args.len() == 1
                        && matches!(expected.kind(), TyKind::Adt(def, _) if self.def_path(*def) == "core::num::niche_types::UsizeNoHighBit")
                    {
                        let ty = TyLowerer::in_body(self, b.owner).lower(base).subst(args);
                        if let TyKind::Adt(def, _) = *ty.kind()
                            && self.def_path(def) == "core::num::niche_types::UsizeNoHighBit"
                            && expected == ty
                            && let Some(Val::Bits(0, _)) =
                                self.eval_in(context, b, call_args[0], Ty::USIZE, args, depth + 1)
                        {
                            // The valid range of this core wrapper includes zero.
                            // Preserve its transparent integer representation.
                            return Some(Val::Bits(0, ty));
                        }
                    }
                    if matches!(expected.kind(), TyKind::Adt(..) | TyKind::Alias(..))
                        && seg.args.is_none()
                    {
                        let mut lower =
                            TyLowerer::with_infer(self, b.owner, &|_| Ty::ERROR, &Const::error);
                        lower.value_path = true;
                        let receiver = lower.lower(base).subst(args);
                        if !receiver.has_errors()
                            && let Some(def) = self.closed_inherent_member(
                                b.owner,
                                receiver,
                                seg.ident.name,
                                DefKind::AssocFn,
                            )
                        {
                            return self.eval_closed_call(
                                context,
                                b,
                                call_args,
                                args,
                                crate::typeck::Callee {
                                    def,
                                    args: Args::EMPTY,
                                },
                                depth,
                            );
                        }
                    }
                    let width = match seg.ident.name.as_str() {
                        "repeat_u8" => 8,
                        "repeat_u16" => 16,
                        _ => return None,
                    };
                    let ty = TyLowerer::in_body(self, b.owner).lower(base).subst(args);
                    if !ty.is_integral() || call_args.len() != 1 {
                        return None;
                    }
                    let Val::Bits(value, _) =
                        self.eval_in(context, b, call_args[0], Ty::USIZE, args, depth + 1)?
                    else {
                        return None;
                    };
                    let mut result = 0;
                    for shift in (0..int_bits(ty, pw)).step_by(width) {
                        result |= (value & ((1 << width) - 1)) << shift;
                    }
                    return Some(Val::Bits(result, ty));
                }
                let hir::ExprKind::Path(hir::QPath::Resolved(_, path)) = &b.expr(*callee).kind
                else {
                    return None;
                };
                let def = match path.res {
                    Res::Def(_, def) => def,
                    Res::SelfCtor(imp) if self.type_of(imp).subst(args) == expected => {
                        let TyKind::Adt(def, _) = *expected.kind() else {
                            return None;
                        };
                        def
                    }
                    _ => return None,
                };
                if self.hir.def_kind(def) == DefKind::Struct
                    && let TyKind::Adt(adt, type_args) = *expected.kind()
                    && adt == def
                {
                    let definition = self.adt_def(adt);
                    let fields = &definition.non_enum_variant().fields;
                    // A one-field constructor starts its data at offset zero.
                    // The native layout provider validates the total representation.
                    if definition.non_enum_variant().shape != hir::CtorShape::Tuple
                        || call_args.len() != 1
                        || fields.len() != 1
                    {
                        return None;
                    }
                    if context.layout.is_none() {
                        let value = self.eval_in(
                            context,
                            b,
                            call_args[0],
                            fields[0].ty.subst(type_args),
                            args,
                            depth + 1,
                        )?;
                        return Some(if value.is_control_flow() {
                            value
                        } else {
                            Val::Struct
                        });
                    }
                    let (size, _) = context.layout?(expected)?;
                    if size > 16 {
                        return None;
                    }
                    let field_ty = fields[0].ty.subst(type_args);
                    let Val::Bits(bits, _) =
                        self.eval_in(context, b, call_args[0], field_ty, args, depth + 1)?
                    else {
                        return None;
                    };
                    return Some(Val::Bits(mask(bits, field_ty, pw), expected));
                }
                let fn_name = self.hir.name(def).as_str();
                if call_args.is_empty() {
                    if matches!(fn_name, "size_of" | "align_of")
                        && matches!(
                            self.def_path(def).as_str(),
                            "core::mem::size_of"
                                | "core::mem::align_of"
                                | "core::intrinsics::size_of"
                                | "core::intrinsics::align_of"
                        )
                    {
                        let generic = path.segments.last()?.args.as_deref()?;
                        let hir::GenericArg::Type(hir_ty) = generic.args.first()? else {
                            return None;
                        };
                        let ty = TyLowerer::in_body(self, b.owner).lower(hir_ty).subst(args);
                        if ty.has_errors() {
                            return None;
                        }
                        if let Some((size, align)) = context.layout.and_then(|layout| layout(ty)) {
                            return Some(Val::Bits(
                                if fn_name == "size_of" { size } else { align },
                                Ty::USIZE,
                            ));
                        }
                        if fn_name == "size_of" {
                            return Some(Val::Bits(self.const_size_of(ty, depth + 1)?, Ty::USIZE));
                        } else {
                            return Some(Val::Bits(self.const_align_of(ty, depth + 1)?, Ty::USIZE));
                        }
                    }
                }
                let item = self.hir.get_item(def)?;
                let hir::ItemKind::Fn(function) = &item.kind else {
                    return None;
                };
                if !function.sig.is_const {
                    return None;
                }
                let generic_count = self.generics_of(def).count() as usize;
                let call_args_ty = if generic_count == 0 {
                    Args::EMPTY
                } else {
                    let written = path.segments.last()?.args.as_deref()?;
                    if written
                        .args
                        .iter()
                        .filter(|arg| !matches!(arg, hir::GenericArg::Lifetime))
                        .count()
                        != generic_count
                    {
                        return None;
                    }
                    let lowered = TyLowerer::in_body(self, b.owner)
                        .lower_args(def, Some(written), &[], None, path.span)
                        .subst(args);
                    if lowered.has_infer()
                        || lowered.has_params()
                        || lowered.as_slice().iter().any(|arg| match *arg {
                            GenericArg::Ty(t) => t.has_errors(),
                            GenericArg::Const(c) => !matches!(c.kind(), ConstKind::Value(_)),
                        })
                    {
                        return None;
                    }
                    lowered
                };
                self.eval_closed_call(
                    context,
                    b,
                    call_args,
                    args,
                    crate::typeck::Callee {
                        def,
                        args: call_args_ty,
                    },
                    depth,
                )
            }
            hir::ExprKind::Path(hir::QPath::Resolved(base, path)) => match path.res {
                Res::Local(local) => context.locals.get(&hir::LocalId(local)).cloned(),
                Res::ConstParam { index, owner } => {
                    let c = args.get(index as usize).and_then(|a| a.as_const());
                    match c {
                        Some(c) if c.try_to_bits().is_some() => {
                            Some(Val::Bits(c.try_to_bits().unwrap(), c.ty()))
                        }
                        Some(c) => Some(Val::Param(c)),
                        None => {
                            let ty = self.const_param_ty(owner, index);
                            let name = path
                                .segments
                                .last()
                                .map_or(urc_span::kw::Empty, |s| s.ident.name);
                            Some(Val::Param(Const::new(ty, ConstKind::Param(index, name))))
                        }
                    }
                }
                Res::Def(DefKind::Const | DefKind::AssocConst, d) => {
                    let (d, member_args) = if let Some(base) = base
                        && let Some(owner) = self.assoc_container(d)
                        && self.is_trait(owner)
                    {
                        let self_ty = TyLowerer::in_body(self, b.owner).lower(base).subst(args);
                        self.trait_const(b.owner, owner, d, self_ty)?
                    } else {
                        (d, args)
                    };
                    let hir::ItemKind::Const { body: Some(cb), .. } = &self.hir.get_item(d)?.kind
                    else {
                        return None;
                    };
                    let ty = self.type_of(d).subst(member_args);
                    match self
                        .eval_const_body_in(context, *cb, ty, member_args)
                        .kind()
                    {
                        ConstKind::Value(v) => Some(Val::Bits(v, ty)),
                        _ => None,
                    }
                }
                _ => None,
            },
            hir::ExprKind::Path(hir::QPath::TypeRelative(base, seg)) => {
                // Expression paths can omit inferred generic arguments, as in
                // `let value: Lazy<u32> = Lazy::INIT`. This scalar fast path
                // must defer to typed MIR rather than diagnose missing types.
                let mut lower = TyLowerer::with_infer(self, b.owner, &|_| Ty::ERROR, &Const::error);
                lower.value_path = true;
                let base_ty = lower.lower(base).subst(args);
                if base_ty.has_errors() {
                    return None;
                }
                if matches!(expected.kind(), TyKind::Adt(..))
                    && let Some(def) = self.closed_inherent_member(
                        b.owner,
                        base_ty,
                        seg.ident.name,
                        DefKind::AssocConst,
                    )
                    && self.type_of(def) == expected
                    && let hir::ItemKind::Const {
                        body: Some(init), ..
                    } = self.hir.get_item(def)?.kind
                {
                    let init = self.hir.body(init);
                    let mut nested = EvalContext {
                        layout: context.layout,
                        ..EvalContext::new(context.fuel)
                    };
                    return self.eval_in(
                        &mut nested,
                        init,
                        init.value,
                        expected,
                        Args::EMPTY,
                        depth + 1,
                    );
                }
                if seg.ident.name.as_str() == "BITS" && base_ty.is_integral() {
                    return Some(Val::Bits(int_bits(base_ty, pw) as u128, Ty::U32));
                }
                if seg.ident.name.as_str() == "MANTISSA_DIGITS" {
                    let digits = match base_ty.kind() {
                        TyKind::Float(hir::FloatTy::F32) => 24,
                        TyKind::Float(hir::FloatTy::F64) => 53,
                        _ => return None,
                    };
                    return Some(Val::Bits(digits, Ty::U32));
                }
                if seg.ident.name.as_str() == "MAX" && base_ty.is_integral() {
                    let bits = int_bits(base_ty, pw);
                    let max_val = if base_ty.is_signed() {
                        (1u128 << (bits - 1)) - 1
                    } else if bits >= 128 {
                        !0u128
                    } else {
                        (1u128 << bits) - 1
                    };
                    return Some(Val::Bits(max_val, base_ty));
                }
                if seg.ident.name.as_str() == "MIN" && base_ty.is_integral() {
                    let min_val = if base_ty.is_signed() {
                        let bits = int_bits(base_ty, pw);
                        mask(1u128 << (bits - 1), base_ty, pw)
                    } else {
                        0u128
                    };
                    return Some(Val::Bits(min_val, base_ty));
                }
                match self.inherent_const(b.owner, base_ty, seg.ident.name)? {
                    Some((item, impl_args)) => {
                        let hir::ItemKind::Const { body: Some(cb), .. } =
                            &self.hir.get_item(item)?.kind
                        else {
                            return None;
                        };
                        let ty = self.type_of(item).subst(impl_args);
                        return match self.eval_const_body_in(context, *cb, ty, impl_args).kind() {
                            ConstKind::Value(v) => Some(Val::Bits(v, ty)),
                            _ => None,
                        };
                    }
                    None => {}
                }
                let trait_def = match seg.res {
                    Res::Def(DefKind::AssocConst, member) => self.assoc_container(member),
                    _ => self.assoc_container(b.owner),
                };
                let trait_def = trait_def.filter(|&def| self.is_trait(def));
                let closed = !base_ty.has_infer() && !base_ty.has_params();
                if let Some(trait_def) = trait_def
                    && !closed
                {
                    for &imp in self.trait_impls(trait_def) {
                        if self.type_of(imp).subst(args) != base_ty {
                            continue;
                        }
                        let Some(item) = self.assoc_item(imp, seg.ident.name, true) else {
                            continue;
                        };
                        let item_hir = self.hir.get_item(item)?;
                        let hir::ItemKind::Const { body: Some(cb), .. } = &item_hir.kind else {
                            continue;
                        };
                        let ty = self.type_of(item).subst(args);
                        if let ConstKind::Value(v) =
                            self.eval_const_body_in(context, *cb, ty, args).kind()
                        {
                            return Some(Val::Bits(v, ty));
                        }
                    }
                }
                // A primitive or concrete type can name a constant from a
                // lexically imported trait, including a default with no impl
                // override. Such paths do not carry a resolved trait in HIR.
                if closed {
                    let mut selected = None;
                    let in_scope = self.hir.traits_in_scope.get(&b.scope);
                    for &trait_def in trait_def.iter().chain(in_scope.into_iter().flatten()) {
                        let Some(member) = self.assoc_item(trait_def, seg.ident.name, true) else {
                            continue;
                        };
                        let Some(value) = self.trait_const(b.owner, trait_def, member, base_ty)
                        else {
                            continue;
                        };
                        if selected.is_some_and(|previous| previous != value) {
                            return None;
                        }
                        selected = Some(value);
                    }
                    if let Some((def, member_args)) = selected
                        && let Some(hir::Item {
                            kind:
                                hir::ItemKind::Const {
                                    body: Some(body), ..
                                },
                            ..
                        }) = self.hir.get_item(def)
                    {
                        let ty = self.type_of(def).subst(member_args);
                        if let ConstKind::Value(value) = self
                            .eval_const_body_in(context, *body, ty, member_args)
                            .kind()
                        {
                            return Some(Val::Bits(value, ty));
                        }
                    }
                }
                None
            }
            _ => None,
        }
    }
}

/// The type of an integer literal in a constant: its suffix, or what's expected.
fn lit_ty(l: &hir::Lit, expected: Ty) -> Ty {
    if l.kind == LitKind::Float && l.suffix.as_str().is_empty() {
        // Type collection can run before inference. Do not guess f64 when a
        // later operand or use may require f32; typed MIR handles that case.
        return if expected.is_float() {
            expected
        } else {
            Ty::ERROR
        };
    }
    if l.kind == LitKind::Bool {
        return Ty::BOOL;
    }
    if l.kind == LitKind::Char {
        return Ty::CHAR;
    }
    if l.kind == LitKind::Byte {
        return Ty::U8;
    }
    match l.suffix.as_str() {
        "" => {
            if expected.is_integral() {
                expected
            } else {
                Ty::I32
            }
        }
        s => match urc_hir::PrimTy::from_name(urc_span::Symbol::intern(s)) {
            Some(p) => crate::lower_ty::prim_ty(p),
            None => expected,
        },
    }
}

impl crate::infer::EvalConst for TyCtxt<'_> {
    fn try_eval_const(&self, c: Const) -> Const {
        let ConstKind::Unevaluated { def, body, args } = c.kind() else {
            return c;
        };
        // Most constants in types don't use the parameters in scope.
        let args = if args.has_infer() {
            self.identity_args(def)
        } else {
            args
        };
        let value = self.eval_const_body(BodyId(body), c.ty(), args);
        match value.kind() {
            ConstKind::Value(_) => value,
            ConstKind::Param(..) if args == self.identity_args(def) => c,
            ConstKind::Param(..) => value,
            _ => c,
        }
    }
}
