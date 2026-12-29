//! Vectors of 8 and 16 bytes in registers (AArch64). What has no instruction here goes through
//! the frame, like for any other value in a register.

use crate::aarch64::{self, reg};
use crate::func::{DEST, FnGen, SRC};
use crate::machine::{Alu, Cond, Lane, Mem, Reg, Size, Xmm, mem};
use crate::scalar::Held;
use urc_mir::mir::*;
use urc_ty::{Ty, TyKind};

/// For operands and results without a register of their own. No local lives in these.
pub(crate) const FIRST: Xmm = Xmm(30);
pub(crate) const SECOND: Xmm = Xmm(31);
pub(crate) const THIRD: Xmm = Xmm(29);

impl aarch64::Asm {
    /// An instruction on up to two vectors, `opcode` with everything but the registers.
    pub(crate) fn vector(&mut self, opcode: u32, dst: Xmm, a: Xmm, b: Option<Xmm>) {
        let b = b.map_or(0, |b| (b.0 as u32) << 16);
        self.emit(opcode | b | ((a.0 as u32) << 5) | dst.0 as u32);
    }

    pub(crate) fn mov_vector(&mut self, dst: Xmm, src: Xmm) {
        if dst != src {
            self.vector(0x4ea01c00, dst, src, Some(src));
        }
    }

    pub(crate) fn load_vector(&mut self, dst: Xmm, at: Mem, bytes: u64) {
        self.transfer(dst.0 as u32, true, at, bytes, true);
    }

    pub(crate) fn store_vector(&mut self, at: Mem, src: Xmm, bytes: u64) {
        self.transfer(src.0 as u32, true, at, bytes, false);
    }

    /// Writes the upper half, and leaves the lower one.
    pub(crate) fn insert_upper(&mut self, dst: Xmm, src: Reg) {
        self.insert_lane(dst, src, 1, 8);
    }

    /// One half of a vector of 16 bytes, or all of 8.
    pub(crate) fn load_half(&mut self, dst: Reg, src: Xmm, upper: bool) {
        let lane = place(u64::from(upper), 8);
        self.emit(0x4e003c00 | lane | ((src.0 as u32) << 5) | reg(dst)); // UMOV
    }

    pub(crate) fn move_half(&mut self, dst: Xmm, src: Xmm, upper: bool) {
        self.vector(0x5e000400 | place(u64::from(upper), 8), dst, src, None); // DUP
    }

    fn insert_lane(&mut self, dst: Xmm, src: Reg, lane: u64, size: u64) {
        self.emit(0x4e001c00 | place(lane, size) | (reg(src) << 5) | dst.0 as u32);
    }
}

/// Which lane, in the instructions that take one.
fn place(lane: u64, size: u64) -> u32 {
    (((lane << 1 | 1) * size) as u32) << 16
}

/// Whether a piece of a vector is one that has its own instructions.
pub(crate) fn is_half(bytes: u64, offset: i32, size: u64) -> bool {
    size == 8 && (offset == 0 || (offset, bytes) == (8, 16))
}

/// A shape of vector: that of its lanes, and of all.
#[derive(Clone, Copy)]
struct Shape {
    element: Ty,
    count: u64,
    size: u64,
    bytes: u64,
    /// The bit for 16 bytes, and that for the size of a lane.
    q: u32,
    sized: u32,
}

impl Shape {
    fn is_int(&self) -> bool {
        self.element.is_integral()
    }
    fn is_float(&self) -> bool {
        matches!(self.element, Ty::F32 | Ty::F64)
    }
    fn is_signed(&self) -> bool {
        self.element.is_signed()
    }
    /// Two lanes at least: one of 8 bytes has instructions of its own.
    fn is_plural(&self) -> bool {
        self.count > 1
    }
}

impl FnGen<'_, '_, '_> {
    /// The bytes of a type that is a vector, or only holds one.
    pub(crate) fn vector_bytes(&self, ty: Ty) -> Option<u64> {
        let mut inner = ty;
        for _ in 0..4 {
            let TyKind::Adt(def, args) = *inner.kind() else {
                return None;
            };
            let adt = self.cx.tcx.adt_def(def);
            if adt.repr.simd {
                let (_, count, size) = self.simd_shape(inner).ok()?;
                let bytes = count * size;
                let whole = self.layout(ty).ok()?.size == bytes;
                return (whole && matches!(bytes, 8 | 16)).then_some(bytes);
            }
            if !adt.is_struct() {
                return None;
            }
            let [field] = adt.non_enum_variant().fields.as_slice() else {
                return None;
            };
            inner = self.mono(field.ty.subst(args));
        }
        None
    }

    fn vector_shape(&self, ty: Ty) -> Option<Shape> {
        let (element, count, size) = self.simd_shape(ty).ok()?;
        let bytes = count * size;
        matches!(bytes, 8 | 16).then_some(Shape {
            element,
            count,
            size,
            bytes,
            q: u32::from(bytes == 16) << 30,
            sized: size.trailing_zeros() << 22,
        })
    }

    /// A register with a vector: its own, or `scratch`.
    pub(crate) fn vector_operand(
        &mut self,
        operand: &Operand,
        bytes: u64,
        scratch: Xmm,
    ) -> Result<Xmm, String> {
        if let Some(place) = operand.place() {
            match self.held(place) {
                Some(Held::Vector(x, _)) => return Ok(x),
                Some(held) if bytes == 8 => {
                    self.load_held(Reg::Rax, held, false);
                    self.a.movq_to_xmm(true, scratch, Reg::Rax);
                    return Ok(scratch);
                }
                _ => {}
            }
            let from = self.place(place, SRC)?;
            self.arm_asm().load_vector(scratch, from.mem(0), bytes);
            return Ok(scratch);
        }
        let slot = self.alloc(bytes, 16);
        self.store_operand(mem(Reg::Rbp, slot), operand, bytes)?;
        self.arm_asm()
            .load_vector(scratch, mem(Reg::Rbp, slot), bytes);
        Ok(scratch)
    }

    /// Where a vector is made: its own register, or a scratch register for now.
    fn vector_target(&self, place: &Place) -> Xmm {
        match self.held(place) {
            Some(Held::Vector(x, _)) => x,
            _ => FIRST,
        }
    }

    pub(crate) fn vector_result(
        &mut self,
        place: &Place,
        from: Xmm,
        bytes: u64,
    ) -> Result<(), String> {
        match self.held(place) {
            Some(Held::Vector(x, _)) => {
                self.arm_asm().mov_vector(x, from);
                return Ok(());
            }
            Some(held) if bytes == 8 => {
                self.a.movq_from_xmm(true, Reg::Rax, from);
                self.store_held(held, Reg::Rax);
                return Ok(());
            }
            _ => {}
        }
        let to = self.place(place, DEST)?;
        self.arm_asm().store_vector(to.mem(0), from, bytes);
        Ok(())
    }

    /// The common intrinsics on vectors. `false` if it isn't one of them.
    pub(crate) fn vector_intrinsic(
        &mut self,
        name: &str,
        args: &[Operand],
        dest: &Place,
    ) -> Result<bool, String> {
        let Some(first) = args.first() else {
            return Ok(false);
        };
        let first_ty = self.operand_ty(first);
        let out_ty = self.mono(urc_mir::mono::place_ty(self.cx.tcx, &self.body, dest));
        if name == "simd_splat" {
            return match self.vector_shape(out_ty) {
                Some(shape) if shape.element == first_ty => self.splat(first, dest, shape),
                _ => Ok(false),
            };
        }
        let Some(shape) = self.vector_shape(first_ty) else {
            return Ok(false);
        };
        let Shape {
            element,
            size,
            bytes,
            q,
            sized,
            ..
        } = shape;
        let same = args.iter().all(|arg| self.operand_ty(arg) == first_ty);
        let int = shape.is_int();
        match name {
            "simd_add"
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
            | "simd_div"
            | "simd_maximum_number_nsz"
            | "simd_minimum_number_nsz"
            | "simd_saturating_add"
            | "simd_saturating_sub"
                if same && args.len() == 2 && (int || shape.is_float()) =>
            {
                if self.layout(out_ty)?.size != bytes || !shape.is_plural() {
                    return Ok(false);
                }
                let lane = Lane {
                    size,
                    signed: shape.is_signed(),
                    float: !int,
                };
                let Some((opcode, swap)) = lane.operation(name) else {
                    return Ok(false);
                };
                let a = self.vector_operand(first, bytes, FIRST)?;
                let b = self.vector_operand(&args[1], bytes, SECOND)?;
                let (a, b) = if swap { (b, a) } else { (a, b) };
                let to = self.vector_target(dest);
                let asm = self.arm_asm();
                asm.vector(opcode | q, to, a, Some(b));
                if name == "simd_ne" {
                    asm.vector(0x2e205800 | q, to, to, None); // NOT
                }
                self.vector_result(dest, to, bytes)?;
            }
            "simd_shl" | "simd_shr"
                if same && args.len() == 2 && out_ty == first_ty && int && shape.is_plural() =>
            {
                let a = self.vector_operand(first, bytes, FIRST)?;
                let mut count = self.vector_operand(&args[1], bytes, SECOND)?;
                let to = self.vector_target(dest);
                let right = name == "simd_shr";
                let unsigned = u32::from(!(right && shape.is_signed())) << 29;
                let asm = self.arm_asm();
                if right {
                    asm.vector(0x2e20b800 | q | sized, SECOND, count, None); // NEG
                    count = SECOND;
                }
                asm.vector(0x0e204400 | q | sized | unsigned, to, a, Some(count));
                self.vector_result(dest, to, bytes)?;
            }
            _ if args.len() == 1
                && out_ty == first_ty
                && shape.is_plural()
                && lanewise(name, shape).is_some() =>
            {
                let opcode = lanewise(name, shape).unwrap();
                let a = self.vector_operand(first, bytes, FIRST)?;
                let to = self.vector_target(dest);
                self.arm_asm().vector(opcode | q, to, a, None);
                self.vector_result(dest, to, bytes)?;
            }
            "simd_fma" | "simd_relaxed_fma"
                if args.len() == 3 && same && shape.is_float() && shape.is_plural() =>
            {
                let a = self.vector_operand(first, bytes, SECOND)?;
                let b = self.vector_operand(&args[1], bytes, THIRD)?;
                let sum = self.vector_operand(&args[2], bytes, FIRST)?;
                let asm = self.arm_asm();
                asm.mov_vector(FIRST, sum);
                let double = u32::from(size == 8) << 22;
                asm.vector(0x0e20cc00 | q | double, FIRST, a, Some(b)); // FMLA
                self.vector_result(dest, FIRST, bytes)?;
            }
            "simd_reduce_any" | "simd_reduce_all" if int => {
                let all = name == "simd_reduce_all";
                let from = self.vector_operand(first, bytes, FIRST)?;
                let opcode = if all { 0x2e31a800 } else { 0x2e30a800 };
                let asm = self.arm_asm();
                asm.vector(opcode | q, FIRST, from, None); // UMINV or UMAXV of bytes
                asm.emit(0x0e013c00 | ((FIRST.0 as u32) << 5) | reg(Reg::Rax));
                let (than, condition) = if all { (0xff, Cond::E) } else { (0, Cond::Ne) };
                self.a.alu_ri(Alu::Cmp, Size::B32, Reg::Rax, than);
                self.a.setcc(condition, Reg::Rax);
                self.a.zx_rr(Size::B8, Reg::Rax, Reg::Rax);
                self.store_result(dest, 1)?;
            }
            "simd_select" if args.len() == 3 && int && out_ty == self.operand_ty(&args[1]) => {
                if self.operand_ty(&args[2]) != out_ty || self.layout(out_ty)?.size != bytes {
                    return Ok(false);
                }
                let mask = self.vector_operand(first, bytes, FIRST)?;
                let a = self.vector_operand(&args[1], bytes, SECOND)?;
                let b = self.vector_operand(&args[2], bytes, THIRD)?;
                let asm = self.arm_asm();
                asm.mov_vector(FIRST, mask);
                asm.vector(0x2e601c00 | q, FIRST, a, Some(b)); // BSL
                self.vector_result(dest, FIRST, bytes)?;
            }
            "simd_extract" if out_ty == element => return self.extract(args, dest, shape),
            "simd_insert"
                if args.len() == 3
                    && out_ty == first_ty
                    && int
                    && self.operand_ty(&args[2]) == element =>
            {
                let lane = self.constant_bits(&args[1])? as u64;
                if lane >= shape.count {
                    return Ok(false);
                }
                let from = self.vector_operand(first, bytes, FIRST)?;
                let value = self.int(&args[2], Reg::Rax)?;
                let asm = self.arm_asm();
                asm.mov_vector(FIRST, from);
                asm.insert_lane(FIRST, value, lane, size);
                self.vector_result(dest, FIRST, bytes)?;
            }
            "simd_reduce_max" | "simd_reduce_min" if int && out_ty == element => {
                if !(shape.count > 2 || (shape.count == 2 && size < 4)) {
                    return Ok(false);
                }
                let mut opcode = 0x0e30a800 | u32::from(!shape.is_signed()) << 29;
                opcode |= u32::from(name == "simd_reduce_min") << 16;
                let from = self.vector_operand(first, bytes, FIRST)?;
                self.arm_asm().vector(opcode | q | sized, FIRST, from, None);
                self.lane_result(dest, FIRST, shape)?;
            }
            "simd_reduce_add_ordered" | "simd_reduce_add_unordered" if int && out_ty == element => {
                let opcode = match (size, shape.count) {
                    (8, 2) => 0x5ef1b800,
                    (4, 2) => 0x0ea0bc00,
                    (1 | 2, _) | (4, 4) => 0x0e31b800 | q | sized,
                    _ => return Ok(false),
                };
                let from = self.vector_operand(first, bytes, FIRST)?;
                let second = (size, shape.count) == (4, 2);
                self.arm_asm()
                    .vector(opcode, FIRST, from, second.then_some(from));
                let zero = |arg: &Operand| {
                    matches!(arg, Operand::Constant(constant)
                        if matches!(constant.kind, ConstValue::Scalar(0)))
                };
                if args.len() == 2 && !zero(&args[1]) {
                    // Added in a register for floats, whose other lanes don't matter.
                    let start = self.int(&args[1], Reg::Rax)?;
                    let asm = self.arm_asm();
                    asm.emit(0x9e670000 | (reg(start) << 5) | SECOND.0 as u32);
                    asm.vector(0x4e208400 | sized, FIRST, FIRST, Some(SECOND));
                }
                self.lane_result(dest, FIRST, shape)?;
            }
            "simd_cast" | "simd_as" => return self.convert(first, dest, shape, out_ty),
            _ => return Ok(false),
        }
        Ok(true)
    }

    fn splat(&mut self, value: &Operand, dest: &Place, shape: Shape) -> Result<bool, String> {
        let Shape { size, bytes, q, .. } = shape;
        if !shape.is_plural() {
            return Ok(false);
        }
        let to = self.vector_target(dest);
        if shape.is_float() {
            let from = self.float(value, SECOND)?;
            let opcode = 0x0e000400 | q | place(0, size);
            self.arm_asm().vector(opcode, to, from, None);
        } else if shape.is_int() {
            let constant = match value {
                Operand::Constant(constant) => match constant.kind {
                    ConstValue::Scalar(value) => Some(value as u64),
                    _ => None,
                },
                _ => None,
            };
            if let Some(value) = constant.filter(|&value| value == 0 || size == 1) {
                let value = value as u32 & 0xff;
                let bits = (value >> 5) << 16 | (value & 31) << 5;
                self.arm_asm()
                    .vector(0x0f00e400 | q | bits, to, Xmm(0), None);
            } else {
                let from = self.int(value, Reg::Rax)?;
                self.arm_asm()
                    .emit(0x0e000c00 | q | place(0, size) | (reg(from) << 5) | to.0 as u32);
            }
        } else {
            return Ok(false);
        }
        self.vector_result(dest, to, bytes)?;
        Ok(true)
    }

    fn extract(&mut self, args: &[Operand], dest: &Place, shape: Shape) -> Result<bool, String> {
        let lane = self.constant_bits(&args[1])? as u64;
        if lane >= shape.count {
            return Ok(false);
        }
        let Shape { size, bytes, .. } = shape;
        if shape.is_float() {
            let from = self.vector_operand(&args[0], bytes, FIRST)?;
            let double = size == 8;
            let to = self.float_target(dest);
            self.arm_asm()
                .vector(0x5e000400 | place(lane, size), to, from, None);
            self.finish_float(dest, to, double)?;
            return Ok(true);
        }
        if !shape.is_int() {
            return Ok(false);
        }
        let from = self.vector_operand(&args[0], bytes, FIRST)?;
        self.lane_to(dest, from, lane, shape)?;
        Ok(true)
    }

    /// Stores the lowest lane, an integer.
    fn lane_result(&mut self, dest: &Place, from: Xmm, shape: Shape) -> Result<(), String> {
        self.lane_to(dest, from, 0, shape)
    }

    fn lane_to(&mut self, dest: &Place, from: Xmm, lane: u64, shape: Shape) -> Result<(), String> {
        let size = shape.size;
        let to = self.target(dest);
        let wide = u32::from(size == 8) << 30;
        // UMOV: what's above the lane is zero.
        let opcode = 0x0e003c00 | wide | place(lane, size);
        self.arm_asm()
            .emit(opcode | ((from.0 as u32) << 5) | reg(to));
        self.finish(dest, to, size, size == 8 || !shape.is_signed())
    }

    /// Lanes of another type.
    fn convert(
        &mut self,
        value: &Operand,
        dest: &Place,
        from: Shape,
        to_ty: Ty,
    ) -> Result<bool, String> {
        let Some(to) = self.vector_shape(to_ty) else {
            return Ok(false);
        };
        if to.count != from.count || !from.is_plural() {
            return Ok(false);
        }
        let unsigned = u32::from(!from.is_signed()) << 29;
        let opcode = match (from.is_int(), to.is_int()) {
            (true, true) if to.size == from.size => None,
            // Shifted to the left by nothing, into lanes twice as wide.
            (true, true) if to.size == from.size * 2 => {
                Some(0x0f00a400 | unsigned | (from.size as u32 * 8) << 16)
            }
            (true, true) if to.size * 2 == from.size => Some(0x0e212800 | to.sized),
            (true, false) if to.is_float() && to.size == from.size && to.size >= 4 => {
                Some(0x0e21d800 | unsigned | to.q | u32::from(to.size == 8) << 22)
            }
            (false, true) if from.is_float() && to.size == from.size => {
                let unsigned = u32::from(!to.is_signed()) << 29;
                Some(0x0ea1b800 | unsigned | to.q | u32::from(to.size == 8) << 22)
            }
            _ => return Ok(false),
        };
        let mut x = self.vector_operand(value, from.bytes, FIRST)?;
        if let Some(opcode) = opcode {
            let target = self.vector_target(dest);
            self.arm_asm().vector(opcode, target, x, None);
            x = target;
        }
        self.vector_result(dest, x, to.bytes)?;
        Ok(true)
    }

    /// Lanes of two vectors in another order. `false` if the shapes don't fit in registers.
    pub(crate) fn vector_shuffle(
        &mut self,
        args: &[Operand],
        dest: &Place,
        out_ty: Ty,
        indices: &[u64],
    ) -> Result<bool, String> {
        let from = self.vector_shape(self.operand_ty(&args[0]));
        let (Some(from), Some(to)) = (from, self.vector_shape(out_ty)) else {
            return Ok(false);
        };
        let Shape { size, bytes, .. } = from;
        let lanes = from.count;
        let run = indices.windows(2).all(|pair| pair[1] == pair[0] + 1);
        let a = self.vector_operand(&args[0], bytes, FIRST)?;
        let b = self.vector_operand(&args[1], bytes, SECOND)?;
        let target = self.vector_target(dest);
        let asm = self.arm_asm();
        let start = indices[0] * size;
        if run && (start == 0 || start == bytes) && to.bytes <= bytes {
            asm.mov_vector(target, if start == 0 { a } else { b });
        } else if run && start == 0 {
            asm.vector(0x4ec03800, target, a, Some(b)); // ZIP1 of halves
        } else if run && start + to.bytes <= 2 * bytes && start < bytes {
            // Also for the upper half of one: what comes after it doesn't matter.
            asm.vector(
                0x2e000000 | from.q | (start as u32) << 11,
                target,
                a,
                Some(b),
            );
        } else if from.bytes == to.bytes
            && let Some(opcode) = pattern(indices, lanes)
        {
            asm.vector(opcode | from.q | from.sized, target, a, Some(b));
        } else if indices.iter().all(|&index| index == indices[0]) {
            let of = if indices[0] < lanes { a } else { b };
            let lane = place(indices[0] % lanes, size);
            asm.vector(0x0e000400 | to.q | lane, target, of, None);
        } else {
            let mut table = [0xffu8; 16];
            for (lane, index) in indices.iter().enumerate() {
                for byte in 0..size {
                    table[lane * size as usize + byte as usize] = (index * size + byte) as u8;
                }
            }
            let half = |i: usize| u64::from_le_bytes(table[i..i + 8].try_into().unwrap());
            asm.mov_ri(Reg::Rax, half(0));
            asm.movq_to_xmm(true, THIRD, Reg::Rax);
            if to.bytes == 16 {
                asm.mov_ri(Reg::Rax, half(8));
                asm.insert_upper(THIRD, Reg::Rax);
            }
            // TBL, from one register or two that follow each other.
            if bytes == 8 {
                asm.vector(0x4ec03800, FIRST, a, Some(b));
                asm.vector(0x0e000000 | to.q, target, FIRST, Some(THIRD));
            } else if indices.iter().all(|&index| index < lanes) {
                asm.vector(0x0e000000 | to.q, target, a, Some(THIRD));
            } else {
                // `b` may have been loaded to the second already, and `a` to the first.
                asm.mov_vector(FIRST, a);
                asm.mov_vector(SECOND, b);
                asm.vector(0x0e002000 | to.q, target, FIRST, Some(THIRD));
            }
        }
        self.vector_result(dest, target, to.bytes)?;
        Ok(true)
    }
}

/// The instruction for an operation on every lane of one vector.
fn lanewise(name: &str, shape: Shape) -> Option<u32> {
    let double = u32::from(shape.size == 8) << 22;
    Some(match (name, shape.size) {
        ("simd_neg", _) if shape.is_int() => 0x2e20b800 | shape.sized,
        ("simd_ctlz", ..8) if shape.is_int() => 0x2e204800 | shape.sized,
        ("simd_ctpop", 1) if shape.is_int() => 0x0e205800,
        ("simd_bitreverse", 1) if shape.is_int() => 0x2e605800,
        ("simd_bswap", 2) if shape.is_int() => 0x0e201800,
        ("simd_bswap", 4) if shape.is_int() => 0x2e200800,
        ("simd_bswap", 8) if shape.is_int() => 0x0e200800,
        _ if !shape.is_float() => return None,
        ("simd_neg", _) => 0x2ea0f800 | double,
        ("simd_fabs", _) => 0x0ea0f800 | double,
        ("simd_ceil", _) => 0x0ea18800 | double,
        ("simd_floor", _) => 0x0e219800 | double,
        ("simd_trunc", _) => 0x0ea19800 | double,
        ("simd_round", _) => 0x2e218800 | double,
        ("simd_round_ties_even", _) => 0x0e218800 | double,
        ("simd_fsqrt", _) => 0x2ea1f800 | double,
        _ => return None,
    })
}

/// The instruction that interleaves two vectors, or takes them apart, in this way.
fn pattern(indices: &[u64], lanes: u64) -> Option<u32> {
    let is = |f: &dyn Fn(u64) -> u64| (0..).zip(indices).all(|(at, &index)| f(at) == index);
    let half = lanes / 2;
    let other = |at: u64| at % 2 * lanes;
    if lanes < 2 {
        return None;
    }
    if is(&|at| at / 2 + other(at)) {
        Some(0x0e003800) // ZIP1
    } else if is(&|at| at / 2 + half + other(at)) {
        Some(0x0e007800) // ZIP2
    } else if is(&|at| at * 2) {
        Some(0x0e001800) // UZP1
    } else if is(&|at| at * 2 + 1) {
        Some(0x0e005800) // UZP2
    } else if is(&|at| at / 2 * 2 + other(at)) {
        Some(0x0e002800) // TRN1
    } else if is(&|at| at / 2 * 2 + 1 + other(at)) {
        Some(0x0e006800) // TRN2
    } else {
        None
    }
}
