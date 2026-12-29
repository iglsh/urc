//! Intrinsics written in terms of other MIR operations: vector operations lane by lane, and
//! those that come down to another one.

use crate::func::{DEST, FnGen};
use crate::machine::*;
use std::sync::Arc;
use urc_hir::DefId;
use urc_mir::mir::*;
use urc_span::Span;
use urc_ty::{Args, Ty, TyKind};

type Result<T> = std::result::Result<T, String>;

fn copy(local: Local) -> Operand {
    Operand::Copy(Place::local(local))
}

fn lanewise_binary(name: &str) -> Option<BinOp> {
    Some(match name {
        "simd_div" => BinOp::Div,
        "simd_rem" => BinOp::Rem,
        _ => return None,
    })
}

fn lanewise_comparison(name: &str) -> Option<BinOp> {
    Some(match name {
        "simd_eq" => BinOp::Eq,
        "simd_ne" => BinOp::Ne,
        "simd_lt" => BinOp::Lt,
        "simd_le" => BinOp::Le,
        "simd_gt" => BinOp::Gt,
        "simd_ge" => BinOp::Ge,
        _ => return None,
    })
}

/// The scalar intrinsic a vector operation applies to every lane, for float lanes with the
/// lane's type to be appended.
fn lanewise_intrinsic(name: &str) -> Option<(&'static str, bool)> {
    Some(match name {
        "simd_fabs" => ("fabs", false),
        "simd_ceil" => ("ceil", true),
        "simd_floor" => ("floor", true),
        "simd_trunc" => ("trunc", true),
        "simd_round" => ("round", true),
        "simd_round_ties_even" => ("round_ties_even_", true),
        "simd_fsqrt" => ("sqrt", true),
        "simd_fsin" => ("sin", true),
        "simd_fcos" => ("cos", true),
        "simd_fexp" => ("exp", true),
        "simd_fexp2" => ("exp2", true),
        "simd_flog" => ("log", true),
        "simd_flog2" => ("log2", true),
        "simd_flog10" => ("log10", true),
        "simd_fma" | "simd_relaxed_fma" => ("fma", true),
        "simd_maximum_number_nsz" => ("maximum_number_nsz_", true),
        "simd_minimum_number_nsz" => ("minimum_number_nsz_", true),
        "simd_bswap" => ("bswap", false),
        "simd_bitreverse" => ("bitreverse", false),
        "simd_ctlz" => ("ctlz", false),
        "simd_cttz" => ("cttz", false),
        "simd_ctpop" => ("ctpop", false),
        _ => return None,
    })
}

/// Intrinsics that never call a function, for operands of up to 64 bits.
pub(crate) fn is_plain(name: &str) -> bool {
    matches!(
        name,
        "ctlz"
            | "ctlz_nonzero"
            | "cttz"
            | "cttz_nonzero"
            | "ctpop"
            | "bswap"
            | "bitreverse"
            | "rotate_left"
            | "rotate_right"
            | "saturating_add"
            | "saturating_sub"
            | "select_unpredictable"
            | "ptr_offset_from"
            | "ptr_offset_from_unsigned"
            | "black_box"
            | "volatile_load"
            | "volatile_store"
            | "carrying_mul_add"
            | "atomic_load"
            | "atomic_store"
            | "atomic_cxchg"
            | "atomic_cxchgweak"
            | "atomic_or"
            | "atomic_and"
            | "atomic_xor"
            | "atomic_nand"
            | "atomic_xadd"
            | "atomic_xsub"
            | "atomic_xchg"
            | "atomic_fence"
            | "sqrtf32"
            | "sqrtf64"
            | "fabsf32"
            | "fabsf64"
            | "ceilf32"
            | "ceilf64"
            | "floorf32"
            | "floorf64"
            | "truncf32"
            | "truncf64"
            | "roundf32"
            | "roundf64"
            | "round_ties_even_f32"
            | "round_ties_even_f64"
            | "fmaf32"
            | "fmaf64"
            | "minimum_number_nsz_f32"
            | "minimum_number_nsz_f64"
            | "maximum_number_nsz_f32"
            | "maximum_number_nsz_f64"
            | "simd_add"
            | "simd_sub"
            | "simd_mul"
            | "simd_and"
            | "simd_or"
            | "simd_xor"
            | "simd_eq"
            | "simd_ne"
            | "simd_lt"
            | "simd_le"
            | "simd_gt"
            | "simd_ge"
            | "simd_shl"
            | "simd_shr"
            | "simd_cast"
            | "simd_neg"
            | "simd_div"
            | "simd_fma"
            | "simd_relaxed_fma"
            | "simd_fabs"
            | "simd_ceil"
            | "simd_floor"
            | "simd_trunc"
            | "simd_round"
            | "simd_round_ties_even"
            | "simd_fsqrt"
            | "simd_maximum_number_nsz"
            | "simd_minimum_number_nsz"
            | "simd_bswap"
            | "simd_bitreverse"
            | "simd_ctlz"
            | "simd_cttz"
            | "simd_ctpop"
            | "simd_select"
            | "simd_splat"
            | "simd_extract"
            | "simd_insert"
            | "simd_shuffle"
            | "simd_saturating_add"
            | "simd_saturating_sub"
            | "simd_reduce_min"
            | "simd_reduce_max"
            | "simd_reduce_any"
            | "simd_reduce_all"
            | "simd_reduce_add_ordered"
            | "simd_reduce_add_unordered"
    )
}

/// Those of them that neither read nor write memory.
pub(crate) fn only_computes(name: &str) -> bool {
    is_plain(name)
        && name != "black_box"
        && !name.starts_with("volatile_")
        && !name.starts_with("atomic_")
}

/// Which argument of an intrinsic is a constant it is made with.
pub(crate) fn constant_argument(name: &str) -> Option<usize> {
    match name {
        "simd_shuffle" => Some(2),
        "simd_extract" | "simd_insert" => Some(1),
        _ => None,
    }
}

/// Intrinsics whose declaration's own body does what they need.
pub(crate) fn uses_library_body(name: &str) -> bool {
    let numbers = ["maximum", "minimum"];
    (numbers.iter().any(|n| name.starts_with(n))
        && !name.ends_with("_nsz_f32")
        && !name.ends_with("_nsz_f64"))
        || [
            "prefetch_",
            "contract_check_",
            "type_id_f",
            "type_id_v",
            "unchecked_funnel_",
        ]
        .iter()
        .any(|prefix| name.starts_with(prefix))
        || matches!(
            name,
            "carryless_mul"
                | "const_allocate"
                | "const_deallocate"
                | "const_make_global"
                | "va_copy"
                | "va_end"
                | "return_address"
                | "size_of_type_id"
        )
}

/// A vector value in memory of this frame.
struct Vector {
    element: Ty,
    count: u64,
    size: u64,
    at: i32,
}

impl Vector {
    fn lane(&self, index: u64) -> Mem {
        mem(Reg::Rbp, self.at + (index * self.size) as i32)
    }
}

impl FnGen<'_, '_, '_> {
    /// A new local of the function being compiled.
    fn new_local(&mut self, ty: Ty) -> Result<Local> {
        let body = Arc::make_mut(&mut self.body);
        body.locals.push(LocalDecl {
            ty,
            mutable: true,
            name: None,
            span: body.span,
        });
        let local = Local(body.locals.len() as u32 - 1);
        self.add_local(ty)?;
        Ok(local)
    }

    fn local_mem(&mut self, local: Local) -> Result<Mem> {
        Ok(self.place(&Place::local(local), DEST)?.mem(0))
    }

    fn vector(&mut self, operand: &Operand) -> Result<Vector> {
        let ty = self.operand_ty(operand);
        let (element, count, size) = self.simd_shape(ty)?;
        let at = self.alloc(size * count, 16);
        self.store_operand(mem(Reg::Rbp, at), operand, size * count)?;
        Ok(Vector {
            element,
            count,
            size,
            at,
        })
    }

    fn new_vector(&mut self, ty: Ty) -> Result<Vector> {
        let (element, count, size) = self.simd_shape(ty)?;
        let at = self.alloc(size * count, 16);
        Ok(Vector {
            element,
            count,
            size,
            at,
        })
    }

    fn finish_vector(&mut self, dest: &Place, vector: &Vector) -> Result<()> {
        let to = self.place(dest, DEST)?;
        self.copy_mem(
            to.mem(0),
            mem(Reg::Rbp, vector.at),
            vector.count * vector.size,
        );
        Ok(())
    }

    fn load_lane(&mut self, local: Local, vector: &Vector, lane: u64) -> Result<()> {
        let to = self.local_mem(local)?;
        self.copy_mem(to, vector.lane(lane), vector.size);
        Ok(())
    }

    fn store_lane(&mut self, vector: &Vector, lane: u64, local: Local) -> Result<()> {
        let from = self.local_mem(local)?;
        self.copy_mem(vector.lane(lane), from, vector.size);
        Ok(())
    }

    /// Jumps to `target` unless the top bit of the mask's lane is set.
    fn skip_lane(&mut self, mask: &Vector, lane: u64, target: Label) {
        self.load_ext(Reg::Rax, mask.lane(lane), mask.size, true);
        self.a.test_rr(Size::B64, Reg::Rax, Reg::Rax);
        self.a.jcc(Cond::Ge, target);
    }

    pub(crate) fn composed_intrinsic(
        &mut self,
        name: &str,
        def: DefId,
        iargs: Args,
        args: &[Operand],
        dest: &Place,
        span: Span,
    ) -> Result<()> {
        let output = self.mono(urc_mir::mono::place_ty(self.cx.tcx, &self.body, dest));
        let scalar_op = match name {
            "fadd_fast" | "fadd_algebraic" => Some(BinOp::Add),
            "fsub_fast" | "fsub_algebraic" => Some(BinOp::Sub),
            "fmul_fast" | "fmul_algebraic" => Some(BinOp::Mul),
            "fdiv_fast" | "fdiv_algebraic" => Some(BinOp::Div),
            "frem_fast" | "frem_algebraic" => Some(BinOp::Rem),
            _ => None,
        };
        if let Some(op) = scalar_op {
            return self.assign(
                dest,
                &Rvalue::BinaryOp(op, args[0].clone(), args[1].clone()),
            );
        }
        if let Some(op) = lanewise_binary(name) {
            let (left, right) = (self.vector(&args[0])?, self.vector(&args[1])?);
            let result = self.new_vector(output)?;
            let (a, b, r) = (
                self.new_local(left.element)?,
                self.new_local(left.element)?,
                self.new_local(left.element)?,
            );
            for lane in 0..left.count {
                self.load_lane(a, &left, lane)?;
                self.load_lane(b, &right, lane)?;
                self.assign(&Place::local(r), &Rvalue::BinaryOp(op, copy(a), copy(b)))?;
                self.store_lane(&result, lane, r)?;
            }
            return self.finish_vector(dest, &result);
        }
        if let Some(op) = lanewise_comparison(name) {
            let (left, right) = (self.vector(&args[0])?, self.vector(&args[1])?);
            let result = self.new_vector(output)?;
            let (a, b) = (self.new_local(left.element)?, self.new_local(left.element)?);
            let is = self.new_local(Ty::BOOL)?;
            for lane in 0..left.count {
                self.load_lane(a, &left, lane)?;
                self.load_lane(b, &right, lane)?;
                self.assign(&Place::local(is), &Rvalue::BinaryOp(op, copy(a), copy(b)))?;
                self.load_scalar(&copy(is), Reg::Rax)?;
                self.a.neg(Size::B64, Reg::Rax);
                self.a
                    .store(Size::from_bytes(result.size), result.lane(lane), Reg::Rax);
            }
            return self.finish_vector(dest, &result);
        }
        if let Some((scalar_name, by_type)) = lanewise_intrinsic(name) {
            let inputs = args
                .iter()
                .map(|arg| self.vector(arg))
                .collect::<Result<Vec<_>>>()?;
            let result = self.new_vector(output)?;
            let element = inputs[0].element;
            let scalar_name = if by_type {
                format!("{scalar_name}{element}")
            } else {
                scalar_name.to_owned()
            };
            let bits = matches!(scalar_name.as_str(), "ctlz" | "cttz" | "ctpop");
            let r = self.new_local(if bits { Ty::U32 } else { element })?;
            let locals = inputs
                .iter()
                .map(|_| self.new_local(element))
                .collect::<Result<Vec<_>>>()?;
            let operands: Vec<_> = locals.iter().map(|&local| copy(local)).collect();
            let widened = self.new_local(element)?;
            let element_args = Args::from_tys(&[element]);
            for lane in 0..result.count {
                for (vector, &local) in inputs.iter().zip(&locals) {
                    self.load_lane(local, vector, lane)?;
                }
                self.intrinsic_named(
                    &scalar_name,
                    def,
                    element_args,
                    &operands,
                    &Place::local(r),
                    span,
                )?;
                if bits {
                    self.assign(
                        &Place::local(widened),
                        &Rvalue::Cast(CastKind::IntToInt, copy(r), element),
                    )?;
                    self.store_lane(&result, lane, widened)?;
                } else {
                    self.store_lane(&result, lane, r)?;
                }
            }
            return self.finish_vector(dest, &result);
        }
        match name {
            "float_to_int_unchecked" => {
                let cast = Rvalue::Cast(CastKind::FloatToInt, args[0].clone(), output);
                self.assign(dest, &cast)
            }
            "fmuladdf32" => self.intrinsic_named("fmaf32", def, iargs, args, dest, span),
            "fmuladdf64" => self.intrinsic_named("fmaf64", def, iargs, args, dest, span),
            "volatile_copy_memory" | "volatile_copy_nonoverlapping_memory" => {
                // `copy` takes the source first.
                let args = [args[1].clone(), args[0].clone(), args[2].clone()];
                self.intrinsic_named("copy", def, iargs, &args, dest, span)
            }
            "volatile_set_memory" => {
                self.intrinsic_named("write_bytes", def, iargs, args, dest, span)
            }
            "unaligned_volatile_load" => {
                self.intrinsic_named("volatile_load", def, iargs, args, dest, span)
            }
            "unaligned_volatile_store" | "nontemporal_store" => {
                self.intrinsic_named("volatile_store", def, iargs, args, dest, span)
            }
            "breakpoint" => {
                self.a.breakpoint();
                Ok(())
            }
            "simd_neg" => {
                let input = self.vector(&args[0])?;
                let result = self.new_vector(output)?;
                let (a, r) = (
                    self.new_local(input.element)?,
                    self.new_local(input.element)?,
                );
                for lane in 0..input.count {
                    self.load_lane(a, &input, lane)?;
                    self.assign(&Place::local(r), &Rvalue::UnaryOp(UnOp::Neg, copy(a)))?;
                    self.store_lane(&result, lane, r)?;
                }
                self.finish_vector(dest, &result)
            }
            "simd_as" => {
                let input = self.vector(&args[0])?;
                let result = self.new_vector(output)?;
                let kind = match (input.element.is_float(), result.element.is_float()) {
                    (false, false) => CastKind::IntToInt,
                    (true, false) => CastKind::FloatToInt,
                    (false, true) => CastKind::IntToFloat,
                    (true, true) => CastKind::FloatToFloat,
                };
                let (a, r) = (
                    self.new_local(input.element)?,
                    self.new_local(result.element)?,
                );
                for lane in 0..input.count {
                    self.load_lane(a, &input, lane)?;
                    self.assign(
                        &Place::local(r),
                        &Rvalue::Cast(kind, copy(a), result.element),
                    )?;
                    self.store_lane(&result, lane, r)?;
                }
                self.finish_vector(dest, &result)
            }
            "simd_cast_ptr" | "simd_expose_provenance" | "simd_with_exposed_provenance" => {
                self.intrinsic_named("transmute", def, iargs, args, dest, span)
            }
            "simd_arith_offset" => {
                let pointers = self.vector(&args[0])?;
                let offsets = self.vector(&args[1])?;
                let TyKind::RawPtr(pointee, _) = *pointers.element.kind() else {
                    return Err("simd_arith_offset needs pointers".into());
                };
                let scale = self.layout(pointee)?.size;
                for lane in 0..pointers.count {
                    self.load_ext(Reg::Rax, offsets.lane(lane), offsets.size, true);
                    self.a.mov_ri(Reg::Rcx, scale);
                    self.a.imul_rr(Size::B64, Reg::Rax, Reg::Rcx);
                    self.a.load(Size::B64, Reg::Rcx, pointers.lane(lane));
                    self.a.alu_rr(Alu::Add, Size::B64, Reg::Rax, Reg::Rcx);
                    self.a.store(Size::B64, pointers.lane(lane), Reg::Rax);
                }
                self.finish_vector(dest, &pointers)
            }
            "simd_select" => {
                let mask = self.vector(&args[0])?;
                let yes = self.vector(&args[1])?;
                let no = self.vector(&args[2])?;
                for lane in 0..yes.count {
                    let skip = self.a.new_label();
                    self.skip_lane(&mask, lane, skip);
                    self.copy_mem(no.lane(lane), yes.lane(lane), yes.size);
                    self.a.bind(skip);
                }
                self.finish_vector(dest, &no)
            }
            "simd_select_bitmask" => {
                // Little endian: lane `i` is bit `i`, in an integer or an array of bytes.
                let mask_size = self.layout(self.operand_ty(&args[0]))?.size;
                let mask = self.alloc(mask_size, 8);
                self.store_operand(mem(Reg::Rbp, mask), &args[0], mask_size)?;
                let yes = self.vector(&args[1])?;
                let no = self.vector(&args[2])?;
                for lane in 0..yes.count {
                    let skip = self.a.new_label();
                    self.load_ext(Reg::Rax, mem(Reg::Rbp, mask + (lane / 8) as i32), 1, false);
                    self.a
                        .alu_ri(Alu::And, Size::B64, Reg::Rax, 1 << (lane % 8));
                    self.a.jcc(Cond::E, skip);
                    self.copy_mem(no.lane(lane), yes.lane(lane), yes.size);
                    self.a.bind(skip);
                }
                self.finish_vector(dest, &no)
            }
            "simd_reduce_add_ordered"
            | "simd_reduce_mul_ordered"
            | "simd_reduce_add_unordered"
            | "simd_reduce_mul_unordered"
            | "simd_reduce_and"
            | "simd_reduce_or"
            | "simd_reduce_xor" => {
                let input = self.vector(&args[0])?;
                let op = match name {
                    "simd_reduce_and" => BinOp::BitAnd,
                    "simd_reduce_or" => BinOp::BitOr,
                    "simd_reduce_xor" => BinOp::BitXor,
                    _ if name.starts_with("simd_reduce_add") => BinOp::Add,
                    _ => BinOp::Mul,
                };
                let (total, a) = (
                    self.new_local(input.element)?,
                    self.new_local(input.element)?,
                );
                let first = if let Some(start) = args.get(1) {
                    self.assign(&Place::local(total), &Rvalue::Use(start.clone()))?;
                    0
                } else {
                    self.load_lane(total, &input, 0)?;
                    1
                };
                for lane in first..input.count {
                    self.load_lane(a, &input, lane)?;
                    self.assign(
                        &Place::local(total),
                        &Rvalue::BinaryOp(op, copy(total), copy(a)),
                    )?;
                }
                self.assign(dest, &Rvalue::Use(copy(total)))
            }
            "simd_gather" | "simd_scatter" => {
                let value = self.vector(&args[0])?;
                let pointers = self.vector(&args[1])?;
                let mask = self.vector(&args[2])?;
                for lane in 0..value.count {
                    let skip = self.a.new_label();
                    self.skip_lane(&mask, lane, skip);
                    self.a.load(Size::B64, Reg::Rsi, pointers.lane(lane));
                    if name == "simd_gather" {
                        self.copy_mem(value.lane(lane), mem(Reg::Rsi, 0), value.size);
                    } else {
                        self.copy_mem(mem(Reg::Rsi, 0), value.lane(lane), value.size);
                    }
                    self.a.bind(skip);
                }
                if name == "simd_gather" {
                    self.finish_vector(dest, &value)?;
                }
                Ok(())
            }
            "simd_masked_load" | "simd_masked_store" => {
                let mask = self.vector(&args[0])?;
                let pointer = self.alloc(8, 8);
                self.store_operand(mem(Reg::Rbp, pointer), &args[1], 8)?;
                let value = self.vector(&args[2])?;
                for lane in 0..value.count {
                    let skip = self.a.new_label();
                    self.skip_lane(&mask, lane, skip);
                    self.a.load(Size::B64, Reg::Rsi, mem(Reg::Rbp, pointer));
                    let place = mem(Reg::Rsi, (lane * value.size) as i32);
                    if name == "simd_masked_load" {
                        self.copy_mem(value.lane(lane), place, value.size);
                    } else {
                        self.copy_mem(place, value.lane(lane), value.size);
                    }
                    self.a.bind(skip);
                }
                if name == "simd_masked_load" {
                    self.finish_vector(dest, &value)?;
                }
                Ok(())
            }
            "simd_funnel_shl" | "simd_funnel_shr" => {
                let high = self.vector(&args[0])?;
                let low = self.vector(&args[1])?;
                let shift = self.vector(&args[2])?;
                let bits = high.size * 8;
                for lane in 0..high.count {
                    // The two halves next to each other, shifted, and the wanted half. A
                    // shift by the whole width would be undefined, so one by one it is.
                    let whole = self.a.new_label();
                    let left = name == "simd_funnel_shl";
                    self.load_sized(Reg::Rcx, shift.lane(lane), high.size);
                    self.a.test_rr(Size::B64, Reg::Rcx, Reg::Rcx);
                    let kept = if left { &high } else { &low };
                    self.load_ext(Reg::Rax, kept.lane(lane), high.size, false);
                    self.a.jcc(Cond::E, whole);
                    self.a.shift_cl(
                        if left { Shift::Shl } else { Shift::Shr },
                        Size::B64,
                        Reg::Rax,
                    );
                    self.a.mov_rr(Size::B64, Reg::R8, Reg::Rax);
                    self.a.mov_ri(Reg::Rax, bits);
                    self.a.alu_rr(Alu::Sub, Size::B64, Reg::Rax, Reg::Rcx);
                    self.a.mov_rr(Size::B64, Reg::Rcx, Reg::Rax);
                    let other = if left { &low } else { &high };
                    self.load_ext(Reg::Rax, other.lane(lane), high.size, false);
                    self.a.shift_cl(
                        if left { Shift::Shr } else { Shift::Shl },
                        Size::B64,
                        Reg::Rax,
                    );
                    self.a.alu_rr(Alu::Or, Size::B64, Reg::Rax, Reg::R8);
                    self.a.bind(whole);
                    self.store_sized(high.lane(lane), Reg::Rax, high.size);
                }
                self.finish_vector(dest, &high)
            }
            "simd_carryless_mul" => {
                let left = self.vector(&args[0])?;
                let right = self.vector(&args[1])?;
                for lane in 0..left.count {
                    self.load_ext(Reg::Rdx, left.lane(lane), left.size, false);
                    self.load_ext(Reg::Rcx, right.lane(lane), left.size, false);
                    self.a.mov_ri(Reg::Rax, 0);
                    let (head, even, done) =
                        (self.a.new_label(), self.a.new_label(), self.a.new_label());
                    self.a.bind(head);
                    self.a.test_rr(Size::B64, Reg::Rcx, Reg::Rcx);
                    self.a.jcc(Cond::E, done);
                    self.a.mov_rr(Size::B64, Reg::R8, Reg::Rcx);
                    self.a.alu_ri(Alu::And, Size::B64, Reg::R8, 1);
                    self.a.jcc(Cond::E, even);
                    self.a.alu_rr(Alu::Xor, Size::B64, Reg::Rax, Reg::Rdx);
                    self.a.bind(even);
                    self.a.shift_ri(Shift::Shl, Size::B64, Reg::Rdx, 1);
                    self.a.shift_ri(Shift::Shr, Size::B64, Reg::Rcx, 1);
                    self.a.jmp(head);
                    self.a.bind(done);
                    self.store_sized(left.lane(lane), Reg::Rax, left.size);
                }
                self.finish_vector(dest, &left)
            }
            _ => Err(format!("the intrinsic `{name}` isn't supported yet")),
        }
    }
}
