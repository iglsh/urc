//! The values of constant expressions, as far as rules need them.

use crate::cx::BodyCx;
use urc_hir::*;
use urc_syntax::token::LitKind;
use urc_ty::consteval::{int_bits, parse_float_lit, parse_int_lit, sext};
use urc_ty::{Ty as Type, TyKind as Kind};

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Value {
    Bool(bool),
    Int(i128),
    /// More than fits in an `i128`.
    Big(u128),
    Float(f64),
    Char(u32),
}

impl Value {
    pub fn is_zero(self) -> bool {
        matches!(self, Value::Int(0) | Value::Float(0.0))
    }

    pub fn is_one(self) -> bool {
        matches!(self, Value::Int(1) | Value::Float(1.0))
    }
}

impl BodyCx<'_> {
    /// The smallest and largest value of an integer type.
    pub fn int_range(&self, ty: Type) -> Option<(i128, u128)> {
        if !matches!(ty.kind(), Kind::Int(_) | Kind::Uint(_)) {
            return None;
        }
        let bits = int_bits(ty, self.tcx.pointer_width);
        Some(match ty.is_signed() {
            true => (-(1i128 << (bits - 1).min(126)) * if bits == 128 { 2 } else { 1 }, (1u128 << (bits - 1)) - 1),
            false => (0, u128::MAX >> (128 - bits)),
        })
    }

    fn fits(&self, value: i128, ty: Type) -> bool {
        self.int_range(ty).is_some_and(|(min, max)| value >= min && (value < 0 || value as u128 <= max))
    }

    /// The value of literals and operators on them.
    pub fn value(&self, e: ExprId) -> Option<Value> {
        self.eval(e, false)
    }

    /// The same, with constants looked up.
    pub fn constant(&self, e: ExprId) -> Option<Value> {
        self.eval(e, true)
    }

    fn eval(&self, e: ExprId, paths: bool) -> Option<Value> {
        let ty = self.ty(e);
        match self.kind(e) {
            ExprKind::Lit(lit) => {
                let text = lit.symbol.as_str();
                match lit.kind {
                    LitKind::Bool => Some(Value::Bool(text == "true")),
                    LitKind::Integer if ty.is_float() => text.replace('_', "").parse().ok().map(Value::Float),
                    LitKind::Integer => {
                        let value = parse_int_lit(text)?;
                        Some(i128::try_from(value).map_or(Value::Big(value), Value::Int))
                    }
                    LitKind::Float => {
                        parse_float_lit(text, Type::F64).map(|bits| Value::Float(f64::from_bits(bits as u64)))
                    }
                    LitKind::Char => urc_ty::consteval::parse_char_lit(text).map(Value::Char),
                    LitKind::Byte => {
                        urc_ty::consteval::parse_char_lit(text).map(|c| Value::Int(c.into()))
                    }
                    _ => None,
                }
            }
            ExprKind::Block(block, None) if block.stmts.is_empty() => self.eval(block.tail?, paths),
            ExprKind::Unary(op, inner) if !self.types.overloaded.contains_key(&e) => {
                match (op, self.eval(*inner, paths)?) {
                    (UnOp::Neg, Value::Int(value)) => value.checked_neg().map(Value::Int),
                    (UnOp::Neg, Value::Float(value)) => Some(Value::Float(-value)),
                    (UnOp::Not, Value::Bool(value)) => Some(Value::Bool(!value)),
                    (UnOp::Not, Value::Int(value)) if ty.is_signed() => Some(Value::Int(!value)),
                    (UnOp::Not, Value::Int(value)) => {
                        let (_, max) = self.int_range(ty)?;
                        let value = max ^ value as u128;
                        Some(i128::try_from(value).map_or(Value::Big(value), Value::Int))
                    }
                    _ => None,
                }
            }
            ExprKind::Binary(op, a, b) if !self.types.overloaded.contains_key(&e) => {
                let (a, b) = (self.eval(*a, paths), self.eval(*b, paths));
                self.eval_binary(*op, ty, a?, b?)
            }
            ExprKind::Cast(inner, _) if ty.is_integral() => match self.eval(*inner, paths)? {
                Value::Int(value) if self.fits(value, ty) => Some(Value::Int(value)),
                Value::Big(value) if self.int_range(ty)?.1 >= value => Some(Value::Big(value)),
                Value::Bool(value) => Some(Value::Int(value.into())),
                Value::Char(value) => Some(Value::Int(value.into())),
                _ => None,
            },
            ExprKind::Path(_) if paths => self.eval_path(e, ty),
            _ => None,
        }
    }

    fn eval_path(&self, e: ExprId, ty: Type) -> Option<Value> {
        let def = self.path_def(e)?;
        if !matches!(self.hir.def_kind(def), DefKind::Const | DefKind::AssocConst) {
            return None;
        }
        let ItemKind::Const { body: Some(body), .. } = &self.hir.get_item(def)?.kind else {
            return None;
        };
        // One that depends on parameters, or that an impl can give another value.
        if self.tcx.generics_of(def).count() != 0 {
            return None;
        }
        if !ty.is_integral() && ty != Type::BOOL && ty != Type::F64 {
            return None;
        }
        let bits = self.tcx.eval_const_body(*body, ty, urc_ty::Args::EMPTY).try_to_bits()?;
        Some(match ty {
            Type::BOOL => Value::Bool(bits != 0),
            Type::F64 => Value::Float(f64::from_bits(bits as u64)),
            _ if ty.is_signed() => Value::Int(sext(bits, ty, self.tcx.pointer_width)),
            _ => i128::try_from(bits).map_or(Value::Big(bits), Value::Int),
        })
    }

    fn eval_binary(&self, op: BinOpKind, ty: Type, a: Value, b: Value) -> Option<Value> {
        use BinOpKind::*;
        match (a, b) {
            (Value::Int(a), Value::Int(b)) => {
                let value = match op {
                    Add => a.checked_add(b)?,
                    Sub => a.checked_sub(b)?,
                    Mul => a.checked_mul(b)?,
                    Div => a.checked_div(b)?,
                    Rem => a.checked_rem(b)?,
                    BitAnd => a & b,
                    BitOr => a | b,
                    BitXor => a ^ b,
                    Shl if (0..127).contains(&b) && a.leading_zeros() as i128 > b + 1 => a << b,
                    Shr if (0..127).contains(&b) => a >> b,
                    Eq => return Some(Value::Bool(a == b)),
                    Ne => return Some(Value::Bool(a != b)),
                    Lt => return Some(Value::Bool(a < b)),
                    Le => return Some(Value::Bool(a <= b)),
                    Gt => return Some(Value::Bool(a > b)),
                    Ge => return Some(Value::Bool(a >= b)),
                    _ => return None,
                };
                self.fits(value, ty).then_some(Value::Int(value))
            }
            (Value::Float(a), Value::Float(b)) => match op {
                Add => Some(Value::Float(a + b)),
                Sub => Some(Value::Float(a - b)),
                Mul => Some(Value::Float(a * b)),
                Div => Some(Value::Float(a / b)),
                Lt => Some(Value::Bool(a < b)),
                Gt => Some(Value::Bool(a > b)),
                _ => None,
            },
            (Value::Bool(a), Value::Bool(b)) => match op {
                And | BitAnd => Some(Value::Bool(a && b)),
                Or | BitOr => Some(Value::Bool(a || b)),
                BitXor => Some(Value::Bool(a != b)),
                Eq => Some(Value::Bool(a == b)),
                Ne => Some(Value::Bool(a != b)),
                _ => None,
            },
            _ => None,
        }
    }
}
