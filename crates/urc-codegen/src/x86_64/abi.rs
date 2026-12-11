//! How arguments and return values travel on x86-64.
//!
//! `extern "C"` follows the System V ABI. Rust calls use a simpler convention of urc's own
//! (everything urc links was compiled by urc): scalars and scalar pairs in registers,
//! other aggregates by pointer to a copy, returned through a hidden pointer.

use urc_mir::layout::{Abi, Layout, LayoutCx, Primitive};
use urc_ty::{Ty, TyKind};
use std::sync::Arc;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RegClass {
    Int,
    Sse,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PassMode {
    /// Zero-sized or uninhabited: not passed.
    Ignore,
    /// In registers: one class per eightbyte (one or two).
    Direct(Vec<RegClass>),
    /// By pointer to a copy the caller makes.
    Indirect,
    /// On the stack, by value (C `MEMORY` class).
    Stack,
}

/// System V classification of a value for `extern "C"`.
pub fn classify_c(cx: &LayoutCx<'_, '_>, ty: Ty, l: &Arc<Layout>) -> PassMode {
    if l.size == 0 {
        return PassMode::Ignore;
    }
    if l.size > 16 {
        return PassMode::Stack;
    }
    let mut classes = vec![None; l.size.div_ceil(8) as usize];
    if classify_fields(cx, ty, 0, &mut classes).is_none() {
        // An unaligned field makes the entire aggregate MEMORY class.
        return PassMode::Stack;
    }
    PassMode::Direct(
        classes
            .into_iter()
            .map(|c| c.unwrap_or(RegClass::Int))
            .collect(),
    )
}

fn classify_fields(
    cx: &LayoutCx<'_, '_>,
    ty: Ty,
    offset: u64,
    out: &mut [Option<RegClass>],
) -> Option<()> {
    let ty = urc_mir::normalize_erasing(cx.tcx, ty);
    let l = cx.layout_of(ty).ok()?;
    if l.size == 0 {
        return Some(());
    }
    if offset % l.align != 0 {
        return None;
    }
    // Recurse through actual field layouts: a mixed {double, int} is SSE/INTEGER,
    // not two integer registers. Union fields merge into the same eightbytes.
    match *ty.kind() {
        TyKind::Adt(def, args) => {
            let adt = cx.tcx.adt_def(def);
            if adt.is_struct() || adt.is_union() {
                for (i, field) in adt.non_enum_variant().fields.iter().enumerate() {
                    classify_fields(cx, field.ty.subst(args), offset + l.field_offset(i), out)?;
                }
                return Some(());
            }
        }
        TyKind::Tuple(fields) => {
            for (i, &field) in fields.as_slice().iter().enumerate() {
                classify_fields(cx, field, offset + l.field_offset(i), out)?;
            }
            return Some(());
        }
        TyKind::Array(element, n) => {
            // A zero-sized array was handled above; a register aggregate has at
            // most sixteen nonzero-sized elements.
            for i in 0..n.try_to_bits()? as usize {
                classify_fields(cx, element, offset + l.field_offset(i), out)?;
            }
            return Some(());
        }
        _ => {}
    }
    match l.abi {
        Abi::Scalar(s) => mark(out, offset, s.prim),
        Abi::ScalarPair(a, b) => {
            mark(out, offset, a.prim);
            mark(out, offset + l.pair_b_offset(8), b.prim);
        }
        _ => {
            for byte in offset..offset + l.size {
                out[byte as usize / 8] = Some(RegClass::Int);
            }
        }
    }
    Some(())
}

fn mark(out: &mut [Option<RegClass>], offset: u64, p: Primitive) {
    let class = if p.is_float() {
        RegClass::Sse
    } else {
        RegClass::Int
    };
    for index in offset / 8..=(offset + p.size(8) - 1) / 8 {
        let slot = &mut out[index as usize];
        *slot = Some(match *slot {
            Some(RegClass::Int) => RegClass::Int,
            _ => class,
        });
    }
}

/// urc's Rust convention.
pub fn classify_rust(l: &Arc<Layout>) -> PassMode {
    if l.size == 0 {
        return PassMode::Ignore;
    }
    match l.abi {
        Abi::Uninhabited => PassMode::Ignore,
        Abi::Scalar(s) if s.prim.size(8) <= 8 => PassMode::Direct(vec![if s.prim.is_float() {
            RegClass::Sse
        } else {
            RegClass::Int
        }]),
        Abi::Scalar(_) => PassMode::Direct(vec![RegClass::Int, RegClass::Int]),
        Abi::ScalarPair(a, b) if a.prim.size(8) <= 8 && b.prim.size(8) <= 8 => {
            PassMode::Direct(vec![
                if a.prim.is_float() {
                    RegClass::Sse
                } else {
                    RegClass::Int
                },
                if b.prim.is_float() {
                    RegClass::Sse
                } else {
                    RegClass::Int
                },
            ])
        }
        _ => PassMode::Indirect,
    }
}
