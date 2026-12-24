//! Byte-level proofs for `TransmuteFrom`.
//!
//! A type is described as alternatives (enum variants, union fields), each of
//! which is a sequence of the values every byte may hold. A transmute is valid
//! when every alternative of the source fits inside one of the destination's.
//! Pointers carry provenance and are never described, so they never convert.

use crate::consteval::int_bits;
use crate::traits::Solver;
use crate::ty::*;
use urc_hir as hir;
use urc_hir::DefId;

/// Types larger than this are not analyzed.
const MAX_BYTES: u128 = 1 << 16;
/// Enough for the variants and unions of real ABI types.
const MAX_ALTERNATIVES: usize = 256;

/// The values one byte may hold, as a set of the 256 initialized values and
/// whether the byte may be uninitialized.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Byte {
    values: [u64; 4],
    uninit: bool,
}

impl Byte {
    const INIT: Byte = Byte {
        values: [u64::MAX; 4],
        uninit: false,
    };
    const PADDING: Byte = Byte {
        values: [u64::MAX; 4],
        uninit: true,
    };

    fn range(low: u8, high: u8) -> Byte {
        let mut byte = Byte {
            values: [0; 4],
            uninit: false,
        };
        for value in low..=high {
            byte.values[usize::from(value) / 64] |= 1 << (value % 64);
        }
        byte
    }

    fn within(self, other: Byte) -> bool {
        (other.uninit || !self.uninit)
            && self
                .values
                .iter()
                .zip(other.values)
                .all(|(a, b)| a & !b == 0)
    }

    fn combine(self, other: Byte, f: impl Fn(u64, u64) -> u64, uninit: bool) -> Byte {
        Byte {
            values: std::array::from_fn(|i| f(self.values[i], other.values[i])),
            uninit,
        }
    }

    fn union(self, other: Byte) -> Byte {
        self.combine(other, |a, b| a | b, self.uninit || other.uninit)
    }

    fn intersection(self, other: Byte) -> Byte {
        self.combine(other, |a, b| a & b, self.uninit && other.uninit)
    }
}

/// Every alternative has the same length: the type's size.
type Alternatives = Vec<Vec<Byte>>;

/// Which way an inexact description may err. Sources describe at least every
/// value the type has, destinations at most.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Side {
    Source,
    Destination,
}

impl Solver<'_, '_> {
    /// Whether every value of `source` is a value of `destination`. `safety`
    /// waives the library invariants of the destination's fields.
    pub(crate) fn proves_transmute(&self, source: Ty, destination: Ty, safety: bool) -> bool {
        let Some(from) = self.byte_alternatives(source, Side::Source, true, 0) else {
            return false;
        };
        let Some(to) = self.byte_alternatives(destination, Side::Destination, safety, 0) else {
            return false;
        };
        from.iter().all(|from| {
            to.iter().any(|to| {
                from.len() == to.len() && from.iter().zip(to).all(|(from, to)| from.within(*to))
            })
        })
    }

    fn byte_alternatives(
        &self,
        ty: Ty,
        side: Side,
        safety: bool,
        depth: u32,
    ) -> Option<Alternatives> {
        if depth > 64 {
            return None;
        }
        let ty = self.infcx.shallow_resolve(ty);
        let init = |bytes: u32| Some(vec![vec![Byte::INIT; bytes as usize]]);
        match *ty.kind() {
            TyKind::Int(_) | TyKind::Uint(_) => init(int_bits(ty, self.tcx.pointer_width) / 8),
            TyKind::Float(hir::FloatTy::F16) => init(2),
            TyKind::Float(hir::FloatTy::F32) => init(4),
            TyKind::Float(hir::FloatTy::F64) => init(8),
            TyKind::Float(hir::FloatTy::F128) => init(16),
            TyKind::Bool => Some(vec![vec![Byte::range(0, 1)]]),
            // Scalar values: 0..=0xD7FF and 0xE000..=0x10FFFF.
            TyKind::Char => {
                let any = Byte::INIT;
                let zero = Byte::range(0, 0);
                Some(
                    [
                        [any, Byte::range(0, 0xD7), zero, zero],
                        [any, Byte::range(0xE0, 0xFF), zero, zero],
                        [any, any, Byte::range(1, 0x10), zero],
                    ]
                    .into_iter()
                    .map(|bytes| bytes.to_vec())
                    .collect(),
                )
            }
            TyKind::Tuple(types) if types.as_slice().is_empty() => Some(vec![Vec::new()]),
            TyKind::Array(element, len) => {
                let len = len.try_to_bits()?;
                if len == 0 {
                    return Some(vec![Vec::new()]);
                }
                let element = self.byte_alternatives(element, side, safety, depth + 1)?;
                let size = element.first()?.len();
                if len.checked_mul(size as u128)? > MAX_BYTES {
                    return None;
                }
                if size == 0 {
                    return Some(vec![Vec::new()]);
                }
                let mut out = vec![Vec::new()];
                // Alternatives multiply with every element, unless each
                // element has just one.
                let element = if element.len().checked_pow(len.min(32) as u32)? > MAX_ALTERNATIVES {
                    vec![single(element, side)?]
                } else {
                    element
                };
                for _ in 0..len {
                    out = append(out, &element, side)?;
                }
                Some(out)
            }
            TyKind::Adt(def, args) => self.adt_alternatives(def, args, side, safety, depth),
            _ => None,
        }
    }

    fn adt_alternatives(
        &self,
        def: DefId,
        args: Args,
        side: Side,
        safety: bool,
        depth: u32,
    ) -> Option<Alternatives> {
        let adt = self.tcx.adt_def(def);
        if self.tcx.lang_item("phantom_data") == Some(def) {
            return Some(vec![Vec::new()]);
        }
        if let Some(tag) = self.tcx.fieldless_enum_repr(def) {
            let size = int_bits(tag, self.tcx.pointer_width) as usize / 8;
            let mut out = Vec::new();
            for variant in &adt.variants {
                let bits = self
                    .tcx
                    .eval_unit_variant_discriminant(variant.def, depth + 1)?;
                // Every supported target is little-endian.
                let bytes = bits.to_le_bytes()[..size]
                    .iter()
                    .map(|byte| Byte::range(*byte, *byte))
                    .collect();
                out.push(bytes);
                if size == 1 {
                    // Tags of one byte are exact however many there are.
                    out = merge(out);
                }
            }
            return bounded(out, side);
        }
        if !self.tcx.native_c_layout || (side == Side::Destination && !safety) {
            return None;
        }
        let (size, _) = self.tcx.const_repr_layout(def, args, depth)?;
        if size > MAX_BYTES {
            return None;
        }
        let size = size as usize;
        let fields = &adt.variants.first()?.fields;
        if adt.is_union() {
            let mut out = Vec::new();
            for field in fields {
                for mut bytes in
                    self.byte_alternatives(field.ty.subst(args), side, safety, depth + 1)?
                {
                    bytes.resize(size, Byte::PADDING);
                    out.push(bytes);
                }
            }
            return bounded(out, side);
        }
        if !adt.is_struct() {
            return None;
        }
        let mut described = Vec::with_capacity(fields.len());
        for field in fields {
            described.push(self.byte_alternatives(
                field.ty.subst(args),
                side,
                safety,
                depth + 1,
            )?);
        }
        if !(adt.repr.c || adt.repr.transparent) && size != 0 {
            return self.unordered_alternatives(described, size, side);
        }
        let mut out = vec![Vec::new()];
        for (field, bytes) in fields.iter().zip(&described) {
            let (_, align) = self
                .tcx
                .const_repr_field_layout(field.ty.subst(args), depth + 1)?;
            let align = adt
                .repr
                .packed
                .map_or(align, |pack| align.min(u128::from(pack))) as usize;
            for prefix in &mut out {
                let offset = prefix.len().next_multiple_of(align);
                prefix.resize(offset, Byte::PADDING);
            }
            out = append(out, bytes, side)?;
        }
        for bytes in &mut out {
            if bytes.len() > size {
                return None;
            }
            bytes.resize(size, Byte::PADDING);
        }
        Some(out)
    }

    /// A default-layout struct whose field order is the compiler's choice: no
    /// byte's position is known, so each has to stand for all of them.
    fn unordered_alternatives(
        &self,
        fields: Vec<Alternatives>,
        size: usize,
        side: Side,
    ) -> Option<Alternatives> {
        let mut every: Option<Byte> = None;
        let mut described = 0;
        for field in fields {
            let bytes = single(field, side)?;
            described += bytes.len();
            for byte in bytes {
                every = Some(every.map_or(byte, |every| match side {
                    Side::Source => every.union(byte),
                    Side::Destination => every.intersection(byte),
                }));
            }
        }
        let mut every = every?;
        if side == Side::Source && described != size {
            every = every.union(Byte::PADDING);
        }
        Some(vec![vec![every; size]])
    }
}

/// Every alternative of `out` followed by every alternative of `next`.
fn append(out: Alternatives, next: &Alternatives, side: Side) -> Option<Alternatives> {
    if let [next] = next.as_slice() {
        let mut out = out;
        for bytes in &mut out {
            bytes.extend_from_slice(next);
        }
        return Some(out);
    }
    if out.len() * next.len() > MAX_ALTERNATIVES {
        let mut bytes = single(out, side)?;
        bytes.extend(single(next.clone(), side)?);
        return Some(vec![bytes]);
    }
    Some(
        out.iter()
            .flat_map(|prefix| {
                next.iter()
                    .map(|next| prefix.iter().chain(next).copied().collect())
            })
            .collect(),
    )
}

fn bounded(out: Alternatives, side: Side) -> Option<Alternatives> {
    let out = merge(out);
    if out.len() > MAX_ALTERNATIVES {
        return Some(vec![single(out, side)?]);
    }
    Some(out)
}

/// Joins alternatives that differ in at most one byte, which stays exact.
fn merge(mut alternatives: Alternatives) -> Alternatives {
    let mut out: Alternatives = Vec::new();
    alternatives.reverse();
    'next: while let Some(candidate) = alternatives.pop() {
        for existing in &mut out {
            let mut different = existing
                .iter_mut()
                .zip(&candidate)
                .filter(|(a, b)| **a != **b);
            match (different.next(), different.next()) {
                (None, _) => continue 'next,
                (Some((a, b)), None) => {
                    *a = a.union(*b);
                    continue 'next;
                }
                _ => {}
            }
        }
        out.push(candidate);
    }
    out
}

/// One sequence standing for all alternatives, erring the way `side` allows.
fn single(alternatives: Alternatives, side: Side) -> Option<Vec<Byte>> {
    let mut alternatives = merge(alternatives).into_iter();
    let mut out = alternatives.next()?;
    if side == Side::Source {
        for bytes in alternatives {
            for (a, b) in out.iter_mut().zip(bytes) {
                *a = a.union(b);
            }
        }
    }
    Some(out)
}
