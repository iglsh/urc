//! Code for scalars that live in registers (see [`crate::homes`]), on AArch64.
//!
//! Everything here is a shortcut. What it doesn't handle takes the general way, which only
//! knows memory: a local with registers of its own then goes through its shadow in the frame,
//! and comes back after the statement.

use crate::aarch64::{self, BinaryFloat};
use crate::func::{DEST, FnGen, Loc};
use crate::homes::{Home, Part};
use crate::machine::*;
use crate::vector::is_half;
use urc_mir::layout::{Abi, Layout, Primitive, TagEncoding, Variants};
use urc_mir::mir::*;
use urc_ty::{Ty, TyKind};

/// A scalar in a register.
#[derive(Clone, Copy)]
pub(crate) enum Held {
    Int(Part),
    Float(Xmm, bool),
    /// A vector, and its 8 or 16 bytes.
    Vector(Xmm, u64),
}

/// What becomes of the overflow flag of a checked operation.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Overflow {
    Store,
    /// Nothing but the next branch reads it.
    Branch,
}

fn alu(op: BinOp) -> Option<Alu> {
    Some(match op {
        BinOp::Add => Alu::Add,
        BinOp::Sub => Alu::Sub,
        BinOp::BitAnd => Alu::And,
        BinOp::BitOr => Alu::Or,
        BinOp::BitXor => Alu::Xor,
        _ => return None,
    })
}

fn condition(op: BinOp, signed: bool) -> Option<Cond> {
    Some(match (op, signed) {
        (BinOp::Eq, _) => Cond::E,
        (BinOp::Ne, _) => Cond::Ne,
        (BinOp::Lt, true) => Cond::L,
        (BinOp::Le, true) => Cond::Le,
        (BinOp::Gt, true) => Cond::G,
        (BinOp::Ge, true) => Cond::Ge,
        (BinOp::Lt, false) => Cond::B,
        (BinOp::Le, false) => Cond::Be,
        (BinOp::Gt, false) => Cond::A,
        (BinOp::Ge, false) => Cond::Ae,
        _ => return None,
    })
}

/// The condition of a comparison of floats: none but `!=` holds for NaN.
fn float_condition(op: BinOp) -> Option<Cond> {
    Some(match op {
        BinOp::Eq => Cond::E,
        BinOp::Ne => Cond::Ne,
        BinOp::Lt => Cond::S,
        BinOp::Le => Cond::Be,
        BinOp::Gt => Cond::G,
        BinOp::Ge => Cond::Ge,
        _ => return None,
    })
}

impl FnGen<'_, '_, '_> {
    pub(crate) fn arm_asm(&mut self) -> &mut aarch64::Asm {
        match &mut self.a {
            Asm::Arm(a) => a,
            Asm::X86(_) => unreachable!("registers for locals are only given out on AArch64"),
        }
    }

    /// The parts of a local in registers.
    pub(crate) fn home(&self, place: &Place) -> Option<Home> {
        match self.loc[place.local.index()] {
            Loc::Home(home) => Some(home),
            _ => None,
        }
    }

    /// Where a projection that stays within a value leads: the offset, size and type.
    fn within(&self, ty: Ty, projection: &[PlaceElem]) -> Option<(i32, u64, Ty)> {
        let mut layout = self.layout(ty).ok()?;
        let mut ty = ty;
        let mut offset = 0;
        for element in projection {
            match element {
                PlaceElem::Field(field, field_ty) => {
                    offset += layout.field_offset(*field as usize) as i32;
                    ty = self.mono(*field_ty);
                    layout = self.layout(ty).ok()?;
                }
                PlaceElem::Downcast(variant) => {
                    layout = self.cx.lcx.variant_layout(&layout, *variant);
                }
                _ => return None,
            }
        }
        Some((offset, layout.size, ty))
    }

    /// The register that has exactly what a place names.
    pub(crate) fn held(&self, place: &Place) -> Option<Held> {
        self.held_at(place.local, &place.projection)
    }

    fn held_at(&self, local: Local, projection: &[PlaceElem]) -> Option<Held> {
        let Loc::Home(home) = self.loc[local.index()] else {
            return None;
        };
        if projection.is_empty() {
            return match home {
                Home::One(part) => Some(Held::Int(part)),
                Home::Float(x, double) => Some(Held::Float(x, double)),
                Home::Vector(x, bytes) => Some(Held::Vector(x, bytes)),
                Home::Two(..) => None,
            };
        }
        let (offset, size, ty) = self.within(self.tys[local.index()], projection)?;
        if size == 0 {
            return None;
        }
        let part = match home {
            Home::One(part) => [Some(part), None],
            Home::Two(a, b) => [Some(a), Some(b)],
            Home::Vector(x, bytes) => {
                return ((offset, size) == (0, bytes)).then_some(Held::Vector(x, bytes));
            }
            Home::Float(x, double) => {
                let whole = offset == 0 && size == if double { 8 } else { 4 };
                return (whole && ty.is_float()).then_some(Held::Float(x, double));
            }
        };
        part.into_iter()
            .flatten()
            .find(|part| (part.offset, part.size) == (offset, size))
            .map(Held::Int)
    }

    /// The pointer that a place in front of a dereference has, and its metadata.
    pub(crate) fn held_pointer(
        &self,
        local: Local,
        projection: &[PlaceElem],
    ) -> Option<(Reg, Option<Reg>)> {
        if let Some(Held::Int(part)) = self.held_at(local, projection) {
            return (part.size == 8).then_some((part.reg, None));
        }
        let Loc::Home(Home::Two(a, b)) = self.loc[local.index()] else {
            return None;
        };
        let (offset, size, _) = self.within(self.tys[local.index()], projection)?;
        ((offset, size) == (0, 16)).then_some((a.reg, Some(b.reg)))
    }

    /// The shadow of a local in the frame, with its current value. If it's going to be
    /// written, the registers get it back at the end of the statement.
    pub(crate) fn shadow(&mut self, local: Local, home: Home, write: bool) -> i32 {
        let index = local.index();
        let slot = match self.shadows[index] {
            Some(slot) => slot,
            None => {
                let slot = self.alloc(16, 8);
                // It stays, and with it what the statement has allocated so far.
                self.locals_frame = self.frame;
                self.shadows[index] = Some(slot);
                slot
            }
        };
        if !self.dirty.contains(&local) {
            if !write || self.fresh != Some(local) {
                self.store_home(mem(Reg::Rbp, slot), home);
            }
            if write {
                self.dirty.push(local);
            }
        }
        slot
    }

    /// Brings back the locals that were written in memory.
    pub(crate) fn settle(&mut self) {
        while let Some(local) = self.dirty.pop() {
            let slot = self.shadows[local.index()].expect("a written shadow");
            let Loc::Home(home) = self.loc[local.index()] else {
                unreachable!()
            };
            match home {
                Home::One(part) => self.load_part(part, mem(Reg::Rbp, slot)),
                Home::Two(a, b) => {
                    self.load_part(a, mem(Reg::Rbp, slot));
                    self.load_part(b, mem(Reg::Rbp, slot));
                }
                Home::Float(x, double) => self.a.load_f(double, x, mem(Reg::Rbp, slot)),
                Home::Vector(x, bytes) => {
                    self.arm_asm().load_vector(x, mem(Reg::Rbp, slot), bytes);
                }
            }
        }
    }

    fn load_part(&mut self, part: Part, at: Mem) {
        let at = Mem {
            disp: at.disp + part.offset,
            ..at
        };
        self.load_ext(part.reg, at, part.size, part.signed);
    }

    pub(crate) fn store_home(&mut self, at: Mem, home: Home) {
        let mut part = |part: Part| {
            let at = Mem {
                disp: at.disp + part.offset,
                ..at
            };
            self.a.store(Size::from_bytes(part.size), at, part.reg);
        };
        match home {
            Home::One(a) => part(a),
            Home::Two(a, b) => {
                part(a);
                part(b);
            }
            Home::Float(x, double) => self.a.store_f(double, at, x),
            Home::Vector(x, bytes) => self.arm_asm().store_vector(at, x, bytes),
        }
    }

    /// Extends a value in a register to all of `dst`.
    pub(crate) fn extend(&mut self, dst: Reg, src: Reg, size: u64, signed: bool) {
        match size {
            8 if dst == src => {}
            8 => self.a.mov_rr(Size::B64, dst, src),
            _ if signed => self.a.sx_rr(Size::from_bytes(size), dst, src),
            _ => self.a.zx_rr(Size::from_bytes(size), dst, src),
        }
    }

    /// Loads what a register has, extended by `signed`.
    pub(crate) fn load_held(&mut self, dst: Reg, held: Held, signed: bool) {
        match held {
            Held::Int(part) if part.size == 8 || part.signed == signed => {
                if part.reg != dst {
                    self.a.mov_rr(Size::B64, dst, part.reg);
                }
            }
            Held::Int(part) => self.extend(dst, part.reg, part.size, signed),
            Held::Float(x, double) => {
                self.a.movq_from_xmm(double, dst, x);
                if signed && !double {
                    self.extend(dst, dst, 4, true);
                }
            }
            Held::Vector(x, _) => self.a.movq_from_xmm(true, dst, x),
        }
    }

    /// Gives a register the scalar in `src`, whatever is above it.
    pub(crate) fn store_held(&mut self, held: Held, src: Reg) {
        match held {
            Held::Int(part) => self.extend(part.reg, src, part.size, part.signed),
            Held::Float(x, double) => self.a.movq_to_xmm(double, x, src),
            Held::Vector(x, _) => self.a.movq_to_xmm(true, x, src),
        }
    }

    /// A register with an integer operand, extended by its type: its own, or `scratch`.
    pub(crate) fn int(&mut self, operand: &Operand, scratch: Reg) -> Result<Reg, String> {
        if let Some(place) = operand.place()
            && let Some(Held::Int(part)) = self.held(place)
            && (part.size == 8 || part.signed == self.operand_ty(operand).is_signed())
        {
            return Ok(part.reg);
        }
        self.load_scalar(operand, scratch)?;
        Ok(scratch)
    }

    /// Registers with two operands: `Rax` and `Rcx` unless they have their own.
    pub(crate) fn ints(&mut self, a: &Operand, b: &Operand) -> Result<(Reg, Reg), String> {
        if made_in_memory(b) {
            self.load_scalars([(a, Reg::Rax), (b, Reg::Rcx)])?;
            return Ok((Reg::Rax, Reg::Rcx));
        }
        Ok((self.int(a, Reg::Rax)?, self.int(b, Reg::Rcx)?))
    }

    fn load_scalars(&mut self, [a, b]: [(&Operand, Reg); 2]) -> Result<(), String> {
        let slot = made_in_memory(b.0).then(|| self.alloc(8, 8));
        if let Some(slot) = slot {
            self.load_scalar(b.0, b.1)?;
            self.a.store(Size::B64, mem(Reg::Rbp, slot), b.1);
        }
        self.load_scalar(a.0, a.1)?;
        match slot {
            Some(slot) => self.a.load(Size::B64, b.1, mem(Reg::Rbp, slot)),
            None => {
                self.load_scalar(b.0, b.1)?;
            }
        }
        Ok(())
    }

    pub(crate) fn float(&mut self, operand: &Operand, scratch: Xmm) -> Result<Xmm, String> {
        if let Some(place) = operand.place()
            && let Some(Held::Float(x, _)) = self.held(place)
        {
            return Ok(x);
        }
        self.load_float(operand, scratch)?;
        Ok(scratch)
    }

    /// The common intrinsics on scalars. `false` if it isn't one of them.
    pub(crate) fn scalar_intrinsic(
        &mut self,
        name: &str,
        iargs: urc_ty::Args,
        args: &[Operand],
        place: &Place,
    ) -> Result<bool, String> {
        let Some(first) = args.first() else {
            return Ok(false);
        };
        let ty = self.operand_ty(first);
        if matches!(ty, Ty::F32 | Ty::F64) {
            let double = ty == Ty::F64;
            let opcode = match name.trim_end_matches(['3', '2', '6', '4']) {
                "sqrtf" => 0x1e21c000,
                "fabsf" | "fabs" => 0x1e20c000,
                "round_ties_even_f" => 0x1e244000,
                "ceilf" => 0x1e24c000,
                "floorf" => 0x1e254000,
                "truncf" => 0x1e25c000,
                "roundf" => 0x1e264000,
                "fmaf" => {
                    let inputs = [
                        self.float(&args[0], Xmm(0))?,
                        self.float(&args[1], Xmm(1))?,
                        self.float(&args[2], Xmm(2))?,
                    ];
                    let to = self.float_target(place);
                    self.arm_asm().fma(double, to, inputs);
                    self.finish_float(place, to, double)?;
                    return Ok(true);
                }
                _ => return Ok(false),
            };
            let from = self.float(first, Xmm(0))?;
            let to = self.float_target(place);
            self.arm_asm().fp1(opcode, double, to, from);
            self.finish_float(place, to, double)?;
            return Ok(true);
        }
        if name == "select_unpredictable" {
            let layout = self.layout(iargs.ty(0))?;
            let Abi::Scalar(scalar) = &layout.abi else {
                return Ok(false);
            };
            if scalar.prim.is_float() || !matches!(layout.size, 1 | 2 | 4 | 8) {
                return Ok(false);
            }
            let (yes, no) = self.ints(&args[1], &args[2])?;
            let condition = self.int(&args[0], Reg::R8)?;
            let a = self.arm_asm();
            a.op3_imm(Alu::Cmp, false, condition, condition, 0);
            a.select(Cond::Ne, Reg::Rax, yes, no);
            self.store_result(place, layout.size)?;
            return Ok(true);
        }
        let size = self.layout(ty)?.size;
        if !ty.is_integral() || !matches!(size, 1 | 2 | 4 | 8) {
            return Ok(false);
        }
        let wide = size == 8;
        let bits = size as u32 * 8;
        match name {
            "rotate_left" | "rotate_right" if size >= 4 => {
                let left = name == "rotate_left";
                let dst = self.target(place);
                if let Some(count) = self.small(&args[1]) {
                    let from = self.int(first, Reg::Rax)?;
                    let count = if left { bits - count % bits } else { count } % bits;
                    self.arm_asm().rotate_imm(wide, dst, from, count);
                } else {
                    let (from, mut count) = self.ints(first, &args[1])?;
                    if left {
                        self.a.mov_rr(Size::B64, Reg::Rcx, count);
                        self.a.neg(Size::B32, Reg::Rcx);
                        count = Reg::Rcx;
                    }
                    self.arm_asm().rotate(wide, dst, from, count);
                }
                self.finish(place, dst, size, !ty.is_signed())?;
            }
            "ctlz" | "ctlz_nonzero" | "cttz" | "cttz_nonzero" if size >= 4 => {
                let mut from = self.int(first, Reg::Rax)?;
                let dst = self.target(place);
                let a = self.arm_asm();
                if name.starts_with("cttz") {
                    a.unary(0x5ac00000, wide, Reg::Rax, from);
                    from = Reg::Rax;
                }
                a.unary(0x5ac01000, wide, dst, from);
                self.finish(place, dst, 4, true)?;
            }
            "bswap" if size >= 4 => {
                let from = self.int(first, Reg::Rax)?;
                let dst = self.target(place);
                let opcode = if wide { 0x5ac00c00 } else { 0x5ac00800 };
                self.arm_asm().unary(opcode, wide, dst, from);
                self.finish(place, dst, size, !ty.is_signed())?;
            }
            "saturating_add" | "saturating_sub" if size >= 4 && !ty.is_signed() => {
                let add = name == "saturating_add";
                let alu = if add { Alu::Add } else { Alu::Sub };
                if let Some(imm) = self.small(&args[1]) {
                    let left = self.int(first, Reg::Rax)?;
                    self.arm_asm().op3_imm(alu, wide, Reg::Rax, left, imm);
                } else {
                    let (left, right) = self.ints(first, &args[1])?;
                    self.arm_asm().op3(alu, wide, Reg::Rax, left, right);
                }
                let dst = self.target(place);
                let a = self.arm_asm();
                a.select_or_fill(Cond::Ae, wide, dst, Reg::Rax, add);
                self.finish(place, dst, size, true)?;
            }
            _ => return Ok(false),
        }
        Ok(true)
    }

    pub(crate) fn float_target(&self, place: &Place) -> Xmm {
        match self.held(place) {
            Some(Held::Float(x, _)) => x,
            _ => Xmm(0),
        }
    }

    pub(crate) fn finish_float(
        &mut self,
        place: &Place,
        from: Xmm,
        double: bool,
    ) -> Result<(), String> {
        if !matches!(self.held(place), Some(Held::Float(..))) {
            let d = self.place(place, DEST)?;
            self.a.store_f(double, d.mem(0), from);
        }
        Ok(())
    }

    /// The exponent of a constant power of two.
    fn power_of_two(&self, operand: &Operand) -> Option<u32> {
        let Operand::Constant(constant) = operand else {
            return None;
        };
        match constant.kind {
            ConstValue::Scalar(value) if value.is_power_of_two() && value < 1 << 63 => {
                Some(value.trailing_zeros())
            }
            _ => None,
        }
    }

    /// A small constant.
    fn small(&self, operand: &Operand) -> Option<u32> {
        let Operand::Constant(constant) = operand else {
            return None;
        };
        match constant.kind {
            ConstValue::Scalar(value) => {
                let value = if constant.ty.is_signed() {
                    let width = self.cx.tcx.pointer_width;
                    urc_ty::consteval::sext(value, constant.ty, width)
                } else {
                    value as i128
                };
                (0..4096).contains(&value).then_some(value as u32)
            }
            _ => None,
        }
    }

    /// Compares two operands of at most a register's size.
    fn compare(&mut self, op: BinOp, a: &Operand, b: &Operand) -> Result<Option<Cond>, String> {
        let ty = self.operand_ty(a);
        if ty.is_float() {
            let Some(condition) = float_condition(op) else {
                return Ok(None);
            };
            if !matches!(ty, Ty::F32 | Ty::F64) {
                return Ok(None);
            }
            let a = self.float(a, Xmm(0))?;
            let b = self.float(b, Xmm(1))?;
            self.arm_asm().ucomi(ty == Ty::F64, a, b);
            return Ok(Some(condition));
        }
        let Some(condition) = condition(op, ty.is_signed()) else {
            return Ok(None);
        };
        if self.layout(ty)?.size > 8 {
            return Ok(None);
        }
        if let Some(imm) = self.small(b) {
            let left = self.int(a, Reg::Rax)?;
            self.arm_asm().op3_imm(Alu::Cmp, true, left, left, imm);
        } else {
            let (left, right) = self.ints(a, b)?;
            self.arm_asm().op3(Alu::Cmp, true, left, left, right);
        }
        Ok(Some(condition))
    }

    /// The registers a result goes to: its own if it has one, else `Rax` for now.
    pub(crate) fn target(&self, place: &Place) -> Reg {
        match self.held(place) {
            Some(Held::Int(part)) => part.reg,
            _ => Reg::Rax,
        }
    }

    /// Finishes what [`Self::target`] started. `clean` results are extended already.
    pub(crate) fn finish(
        &mut self,
        place: &Place,
        reg: Reg,
        size: u64,
        clean: bool,
    ) -> Result<(), String> {
        match self.held(place) {
            Some(Held::Int(part)) if part.reg == reg => {
                if !clean {
                    self.extend(reg, reg, part.size, part.signed);
                }
                Ok(())
            }
            _ => self.store_result(place, size),
        }
    }

    /// An operation on scalars. `false` if it isn't one of the common ones.
    pub(crate) fn scalar_binary(
        &mut self,
        place: &Place,
        op: BinOp,
        a: &Operand,
        b: &Operand,
    ) -> Result<bool, String> {
        let ty = self.operand_ty(a);
        if ty.is_float() {
            let op = match op {
                BinOp::Add => BinaryFloat::Add,
                BinOp::Sub => BinaryFloat::Sub,
                BinOp::Mul => BinaryFloat::Mul,
                BinOp::Div => BinaryFloat::Div,
                _ if op.is_comparison() => return self.comparison(place, op, a, b),
                _ => return Ok(false),
            };
            if !matches!(ty, Ty::F32 | Ty::F64) {
                return Ok(false);
            }
            let double = ty == Ty::F64;
            let a = self.float(a, Xmm(0))?;
            let b = self.float(b, Xmm(1))?;
            if let Some(Held::Float(x, _)) = self.held(place) {
                self.arm_asm().fp3(op, double, x, a, b);
            } else {
                self.arm_asm().fp3(op, double, Xmm(0), a, b);
                let d = self.place(place, DEST)?;
                self.a.store_f(double, d.mem(0), Xmm(0));
            }
            return Ok(true);
        }
        let size = self.layout(ty)?.size;
        if size > 8 || size == 0 {
            return Ok(false);
        }
        if op.is_comparison() {
            return self.comparison(place, op, a, b);
        }
        if op == BinOp::Cmp {
            // The condition of `>` tells how the type is compared.
            if self.compare(BinOp::Gt, a, b)?.is_none() {
                return Ok(false);
            }
            let (more, not_less) = if ty.is_signed() {
                (Cond::G, Cond::Ge)
            } else {
                (Cond::A, Cond::Ae)
            };
            let dst = self.target(place);
            self.a.setcc(more, dst);
            self.arm_asm()
                .select_or_fill(not_less, false, dst, dst, true);
            self.finish(place, dst, 1, false)?;
            return Ok(true);
        }
        let signed = ty.is_signed();
        let bits = size as u32 * 8;
        let dst = self.target(place);
        let mut clean = size == 8;
        if let BinOp::Mul | BinOp::Div | BinOp::Rem = op
            && (op == BinOp::Mul || !signed)
            && let Some(shift) = self.power_of_two(b).filter(|&shift| shift != 0)
        {
            let left = self.int(a, Reg::Rax)?;
            let asm = self.arm_asm();
            match op {
                BinOp::Mul => asm.shift3_imm(Shift::Shl, true, dst, left, shift),
                BinOp::Div => asm.shift3_imm(Shift::Shr, true, dst, left, shift),
                _ => asm.low_bits(dst, left, shift),
            }
            self.finish(place, dst, size, clean || op != BinOp::Mul)?;
            return Ok(true);
        }
        match op {
            BinOp::Add | BinOp::Sub => {
                let alu = alu(op).unwrap();
                if let Some(imm) = self.small(b) {
                    let left = self.int(a, Reg::Rax)?;
                    self.arm_asm().op3_imm(alu, true, dst, left, imm);
                } else {
                    let (left, right) = self.ints(a, b)?;
                    self.arm_asm().op3(alu, true, dst, left, right);
                }
            }
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                let alu = alu(op).unwrap();
                let mut done = false;
                if let Operand::Constant(constant) = b
                    && let ConstValue::Scalar(value) = constant.kind
                {
                    // Extended like the other one, for a result that is too.
                    let shift = 64 - bits;
                    let value = (value as u64) << shift;
                    let value = if signed {
                        ((value as i64) >> shift) as u64
                    } else {
                        value >> shift
                    };
                    let left = self.int(a, Reg::Rax)?;
                    done = self.arm_asm().logical_imm(alu, dst, left, value);
                }
                if !done {
                    let (left, right) = self.ints(a, b)?;
                    self.arm_asm().op3(alu, true, dst, left, right);
                }
                clean = true;
            }
            BinOp::Mul => {
                let (left, right) = self.ints(a, b)?;
                self.arm_asm().mul3(dst, left, right);
            }
            BinOp::Div | BinOp::Rem => {
                let (left, right) = self.ints(a, b)?;
                let remainder = op == BinOp::Rem;
                self.arm_asm().div3(signed, remainder, dst, left, right);
            }
            BinOp::Shl | BinOp::Shr => {
                let shift = match (op, signed) {
                    (BinOp::Shl, _) => Shift::Shl,
                    (_, true) => Shift::Sar,
                    _ => Shift::Shr,
                };
                if let Some(imm) = self.small(b) {
                    let left = self.int(a, Reg::Rax)?;
                    let imm = imm & (bits - 1);
                    self.arm_asm().shift3_imm(shift, true, dst, left, imm);
                } else {
                    let (left, count) = self.ints(a, b)?;
                    let count = if size == 8 {
                        count
                    } else {
                        self.a.mov_rr(Size::B64, Reg::Rcx, count);
                        self.a
                            .alu_ri(Alu::And, Size::B32, Reg::Rcx, bits as i32 - 1);
                        Reg::Rcx
                    };
                    self.arm_asm().shift3(shift, true, dst, left, count);
                }
                clean |= op == BinOp::Shr;
            }
            BinOp::Offset => {
                let pointee = match *ty.kind() {
                    TyKind::RawPtr(inner, _) | TyKind::Ref(inner, _) => inner,
                    _ => Ty::U8,
                };
                let layout = self.layout(pointee)?;
                let stride = layout.size.next_multiple_of(layout.align);
                if stride == 0 {
                    let left = self.int(a, Reg::Rax)?;
                    if dst != left {
                        self.a.mov_rr(Size::B64, dst, left);
                    }
                } else if let Some(offset) = self
                    .small(b)
                    .and_then(|count| u32::try_from(count as u64 * stride).ok())
                    && offset < 4096
                {
                    let left = self.int(a, Reg::Rax)?;
                    self.arm_asm().op3_imm(Alu::Add, true, dst, left, offset);
                } else if let Operand::Constant(count) = b
                    && let ConstValue::Scalar(count) = count.kind
                    && let Some(back) = (count as u64).wrapping_neg().checked_mul(stride)
                    && back < 4096
                {
                    let left = self.int(a, Reg::Rax)?;
                    self.arm_asm()
                        .op3_imm(Alu::Sub, true, dst, left, back as u32);
                } else {
                    let (left, count) = self.ints(a, b)?;
                    if stride.is_power_of_two() {
                        let shift = stride.trailing_zeros();
                        self.arm_asm().add_shifted(dst, left, count, shift);
                    } else {
                        self.arm_asm().scaled(dst, count, stride, left);
                    }
                }
            }
            _ => return Ok(false),
        }
        self.finish(place, dst, size, clean)?;
        Ok(true)
    }

    /// Chooses between two scalars.
    pub(crate) fn scalar_select(
        &mut self,
        place: &Place,
        [condition, a, b]: &[Operand; 3],
        tested: Option<(Local, Cond)>,
    ) -> Result<(), String> {
        let ty = self.operand_ty(a);
        // The comparison may have been just now.
        let tested = tested.filter(|(local, _)| {
            condition
                .place()
                .is_some_and(|place| place.is_local() && place.local == *local)
        });
        let test = |this: &mut Self| -> Result<Cond, String> {
            if let Some((_, condition)) = tested {
                return Ok(condition);
            }
            let condition = this.int(condition, Reg::R8)?;
            this.arm_asm()
                .op3_imm(Alu::Cmp, false, condition, condition, 0);
            Ok(Cond::Ne)
        };
        if matches!(ty, Ty::F32 | Ty::F64) {
            let double = ty == Ty::F64;
            let a = self.float(a, Xmm(0))?;
            let b = self.float(b, Xmm(1))?;
            let condition = test(self)?;
            let to = self.float_target(place);
            self.arm_asm().select_float(condition, double, to, a, b);
            return self.finish_float(place, to, double);
        }
        let size = self.layout(ty)?.size;
        let (a, b) = self.ints(a, b)?;
        let condition = test(self)?;
        let to = self.target(place);
        self.arm_asm().select(condition, to, a, b);
        // Both are extended by their type, which is that of the place.
        self.finish(place, to, size, true)
    }

    fn comparison(
        &mut self,
        place: &Place,
        op: BinOp,
        a: &Operand,
        b: &Operand,
    ) -> Result<bool, String> {
        let Some(condition) = self.compare(op, a, b)? else {
            return Ok(false);
        };
        let dst = self.target(place);
        self.a.setcc(condition, dst);
        self.finish(place, dst, 1, true)?;
        if place.is_local() && self.dirty.is_empty() {
            self.tested = Some((place.local, condition));
        }
        Ok(true)
    }

    pub(crate) fn scalar_checked(
        &mut self,
        place: &Place,
        op: BinOp,
        a: &Operand,
        b: &Operand,
    ) -> Result<bool, String> {
        let done = self.checked(place, op, a, b, Overflow::Store)?;
        Ok(done.is_some())
    }

    /// `(result, overflowed) = a op b`, and the condition for having overflowed.
    fn checked(
        &mut self,
        place: &Place,
        op: BinOp,
        a: &Operand,
        b: &Operand,
        overflow: Overflow,
    ) -> Result<Option<Cond>, String> {
        let ty = self.operand_ty(a);
        let layout = self.layout(ty)?;
        let (size, signed) = (layout.size, ty.is_signed());
        if !matches!(size, 1 | 2 | 4 | 8) {
            return Ok(None);
        }
        // The operands may still need their registers, but not after this.
        let wide = size == 8;
        let mut condition = match (signed, op) {
            (true, _) => Cond::O,
            _ => Cond::B,
        };
        // Narrow ones are done with all bits. The result fits if extending doesn't change it.
        let mut narrow = size < 4;
        let full = wide || narrow;
        if op == BinOp::Mul {
            let (left, right) = self.ints(a, b)?;
            if wide {
                self.arm_asm().mul_checked(signed, Reg::Rax, left, right);
                condition = Cond::Ne;
            } else {
                self.arm_asm().mul3(Reg::Rax, left, right);
                narrow = true;
            }
        } else if !matches!(op, BinOp::Add | BinOp::Sub) {
            return Ok(None);
        } else if let Some(imm) = self.small(b) {
            let left = self.int(a, Reg::Rax)?;
            let alu = alu(op).unwrap();
            self.arm_asm().op3_imm(alu, full, Reg::Rax, left, imm);
        } else {
            let (left, right) = self.ints(a, b)?;
            let alu = alu(op).unwrap();
            self.arm_asm().op3(alu, full, Reg::Rax, left, right);
        }
        if narrow {
            self.extend(Reg::Rcx, Reg::Rax, size, signed);
            self.arm_asm()
                .op3(Alu::Cmp, true, Reg::Rcx, Reg::Rcx, Reg::Rax);
            condition = Cond::Ne;
        }
        if place.is_local()
            && let Some(Home::Two(value, flag)) = self.home(place)
        {
            if overflow == Overflow::Store {
                self.a.setcc(condition, flag.reg);
            }
            // Extending leaves the flags alone.
            self.extend(value.reg, Reg::Rax, value.size, value.signed);
            return Ok(Some(condition));
        }
        if overflow == Overflow::Store {
            self.a.setcc(condition, Reg::Rdx);
        }
        let d = self.place(place, DEST)?;
        self.store_sized(d.mem(0), Reg::Rax, size);
        if overflow == Overflow::Store {
            let flag = d.layout_field(1);
            self.a.store(Size::B8, d.mem(flag), Reg::Rdx);
        }
        Ok(Some(condition))
    }

    /// Ends a block whose last statement only computes what its branch depends on.
    pub(crate) fn fused_end(&mut self, block: &BasicBlockData) -> Result<bool, String> {
        let (Some(statement), Some(terminator)) = (block.stmts.last(), &block.terminator) else {
            return Ok(false);
        };
        let StatementKind::Assign(place, value) = &statement.kind else {
            return Ok(false);
        };
        if let Rvalue::Discriminant(of) = value {
            return self.discriminant_end(place, of, terminator);
        }
        if !place.is_local()
            || !matches!(
                self.tys[place.local.index()].kind(),
                TyKind::Bool | TyKind::Tuple(_)
            )
        {
            return Ok(false);
        }
        let (discr, on_true, on_false) = match &terminator.kind {
            TerminatorKind::SwitchInt {
                discr,
                targets,
                otherwise,
            } => match targets.as_slice() {
                [(0, target)] => (discr, Some(*otherwise), Some(*target)),
                [(1, target)] => (discr, Some(*target), Some(*otherwise)),
                _ => return Ok(false),
            },
            TerminatorKind::Assert {
                cond,
                expected,
                target,
                ..
            } => {
                if *expected {
                    (cond, Some(*target), None)
                } else {
                    (cond, None, Some(*target))
                }
            }
            _ => return Ok(false),
        };
        let Some(tested) = discr.place() else {
            return Ok(false);
        };
        let [reads, flags] = self.reads[place.local.index()];
        if tested.local != place.local {
            return Ok(false);
        }
        let condition = match value {
            // Something else reads it too: writing a register leaves the flags alone.
            Rvalue::BinaryOp(op, a, b)
                if op.is_comparison()
                    && tested.is_local()
                    && let Some(Held::Int(part)) = self.held(place) =>
            {
                let condition = self.compare(*op, a, b)?;
                if let Some(condition) = condition
                    && reads != 1
                {
                    self.a.setcc(condition, part.reg);
                }
                condition
            }
            Rvalue::BinaryOp(op, a, b) if op.is_comparison() && tested.is_local() && reads == 1 => {
                self.compare(*op, a, b)?
            }
            Rvalue::CheckedBinaryOp(op, a, b)
                if matches!(tested.projection.as_slice(), [PlaceElem::Field(1, _)])
                    && (reads, flags) == (0, 1) =>
            {
                self.checked(place, *op, a, b, Overflow::Branch)?
            }
            _ => None,
        };
        let Some(condition) = condition else {
            return Ok(false);
        };
        // Written before the branch leaves.
        self.settle();
        let cold = |this: &mut Self| {
            let label = this.a.new_label();
            this.cold.push((label, terminator.clone(), block.scope));
            label
        };
        match (on_true, on_false) {
            (Some(yes), Some(no)) => self.branch(condition, yes, no),
            (Some(yes), None) => {
                let fail = cold(self);
                self.a.jcc(condition.negate(), fail);
                self.jump(yes);
            }
            (None, Some(no)) => {
                let fail = cold(self);
                self.a.jcc(condition, fail);
                self.jump(no);
            }
            (None, None) => unreachable!(),
        }
        Ok(true)
    }

    pub(crate) fn branch(&mut self, condition: Cond, yes: BasicBlock, no: BasicBlock) {
        if yes.index() == self.next_block {
            let label = self.block_label(no);
            self.a.jcc(condition.negate(), label);
        } else {
            let label = self.block_label(yes);
            self.a.jcc(condition, label);
            self.jump(no);
        }
    }

    /// Ends a block that decides by the variant of an enum.
    fn discriminant_end(
        &mut self,
        place: &Place,
        of: &Place,
        terminator: &Terminator,
    ) -> Result<bool, String> {
        let TerminatorKind::SwitchInt {
            discr,
            targets,
            otherwise,
        } = &terminator.kind
        else {
            return Ok(false);
        };
        if !place.is_local()
            || discr.place() != Some(place)
            || self.reads[place.local.index()] != [1, 0]
        {
            return Ok(false);
        }
        let Some([niche, other]) = self.compare_niche(of)? else {
            return Ok(false);
        };
        let bits = self.layout(self.tys[place.local.index()])?.size as u32 * 8;
        let target = |value: i128| {
            let same =
                |&&(tested, _): &&(u128, BasicBlock)| (tested ^ value as u128) << (128 - bits) == 0;
            targets
                .iter()
                .find(same)
                .map_or(*otherwise, |found| found.1)
        };
        self.branch(Cond::E, target(niche), target(other));
        Ok(true)
    }

    /// The part of a value that says which variant it is, in a register.
    fn tag(&mut self, of: &Place, offset: i32, size: u64, signed: bool) -> Result<Reg, String> {
        if let Some(home) = self.home(of)
            && let Some((start, ..)) = self.within(self.tys[of.local.index()], &of.projection)
        {
            let parts = match home {
                Home::One(a) => [Some(a), None],
                Home::Two(a, b) => [Some(a), Some(b)],
                Home::Float(..) | Home::Vector(..) => [None, None],
            };
            let mut parts = parts.into_iter().flatten();
            if let Some(part) =
                parts.find(|part| (part.offset, part.size) == (start + offset, size))
            {
                if size == 8 || part.signed == signed {
                    return Ok(part.reg);
                }
                self.extend(Reg::Rax, part.reg, size, signed);
                return Ok(Reg::Rax);
            }
        }
        let source = self.place(of, crate::func::SRC)?;
        self.load_ext(Reg::Rax, source.mem(offset), size, signed);
        Ok(Reg::Rax)
    }

    /// Compares the tag of an enum that has one variant in a niche with that niche. The result
    /// has the discriminants of that variant and of the other one.
    fn compare_niche(&mut self, of: &Place) -> Result<Option<[i128; 2]>, String> {
        let ty = urc_mir::mono::place_ty(self.cx.tcx, &self.body, of);
        let ty = self.mono(ty);
        let layout = self.layout(ty)?;
        let (
            TyKind::Adt(def, _),
            Variants::Multiple {
                tag,
                encoding:
                    TagEncoding::Niche {
                        untagged,
                        variants_start,
                        variants_end,
                        niche_start,
                    },
                tag_offset,
                ..
            },
        ) = (ty.kind(), &layout.variants)
        else {
            return Ok(None);
        };
        let size = tag.prim.size(8);
        if variants_start != variants_end || !matches!(size, 1 | 2 | 4 | 8) {
            return Ok(None);
        }
        let discriminants = urc_mir::discriminants(self.cx.tcx, &self.cx.tcx.adt_def(*def));
        let value = |variant: u32| discriminants.get(variant as usize).copied().unwrap_or(0);
        let values = [value(*variants_start), value(*untagged)];
        let tag = self.tag(of, *tag_offset as i32, size, false)?;
        let niche = *niche_start as u64 & (u64::MAX >> (64 - size * 8));
        if niche < 4096 {
            self.arm_asm()
                .op3_imm(Alu::Cmp, true, tag, tag, niche as u32);
        } else {
            self.a.mov_ri(Reg::Rcx, niche);
            self.arm_asm().op3(Alu::Cmp, true, tag, tag, Reg::Rcx);
        }
        Ok(Some(values))
    }

    /// `place = discriminant(of)`, for the simpler encodings.
    pub(crate) fn scalar_discriminant(
        &mut self,
        place: &Place,
        of: &Place,
        size: u64,
    ) -> Result<bool, String> {
        if size > 8 {
            return Ok(false);
        }
        let dst = self.target(place);
        if let Some(values) = self.compare_niche(of)? {
            match values {
                [1, 0] => self.a.setcc(Cond::E, dst),
                [0, 1] => self.a.setcc(Cond::Ne, dst),
                [niche, other] => {
                    self.a.mov_ri(Reg::Rcx, niche as u64);
                    self.a.mov_ri(Reg::Rax, other as u64);
                    self.a.cmov(Cond::E, Reg::Rax, Reg::Rcx);
                    self.store_result(place, size)?;
                    return Ok(true);
                }
            }
            self.finish(place, dst, size, true)?;
            return Ok(true);
        }
        let ty = urc_mir::mono::place_ty(self.cx.tcx, &self.body, of);
        let layout = self.layout(ty)?;
        let Variants::Multiple {
            tag,
            encoding: TagEncoding::Direct,
            tag_offset,
            ..
        } = &layout.variants
        else {
            return Ok(false);
        };
        let tag_size = tag.prim.size(8);
        if tag_size > 8 {
            return Ok(false);
        }
        let signed = matches!(tag.prim, Primitive::Int(_, true));
        let tag = self.tag(of, *tag_offset as i32, tag_size, signed)?;
        self.a.mov_rr(Size::B64, dst, tag);
        self.finish(place, dst, size, false)?;
        Ok(true)
    }

    /// A cast that only changes the type or the width. `false` if it isn't that simple.
    pub(crate) fn scalar_cast(
        &mut self,
        place: &Place,
        kind: CastKind,
        operand: &Operand,
        (to_ty, to): (Ty, &Layout),
    ) -> Result<bool, String> {
        let ty = self.operand_ty(operand);
        let from = self.layout(ty)?;
        match kind {
            CastKind::PtrToPtr | CastKind::Transmute if from.size == to.size => {
                self.copy_held(place, operand)
            }
            CastKind::PtrToPtr => {
                // Without its metadata.
                if let Some(from) = operand.place().filter(|from| from.is_local())
                    && let Some(Home::Two(address, _)) = self.home(from)
                    && to.size == 8
                {
                    if let Some(held) = self.held(place) {
                        self.store_held(held, address.reg);
                    } else {
                        let d = self.place(place, DEST)?;
                        self.a.store(Size::B64, d.mem(0), address.reg);
                    }
                    return Ok(true);
                }
                Ok(false)
            }
            CastKind::IntToInt | CastKind::PtrToAddr | CastKind::AddrToPtr => {
                if from.size > 8 || to.size > 8 || matches!(ty.kind(), TyKind::Adt(..)) {
                    return Ok(false);
                }
                let source = self.int(operand, Reg::Rax)?;
                if let Some(Held::Int(part)) = self.held(place)
                    && from.size <= to.size
                    && (part.signed == ty.is_signed() || !ty.is_signed() && from.size < to.size)
                {
                    // It's extended in the same way already.
                    if part.reg != source {
                        self.a.mov_rr(Size::B64, part.reg, source);
                    }
                } else if let Some(held) = self.held(place) {
                    self.store_held(held, source);
                } else {
                    let d = self.place(place, DEST)?;
                    self.store_sized(d.mem(0), source, to.size);
                }
                Ok(true)
            }
            CastKind::IntToFloat if from.size <= 8 && matches!(to_ty, Ty::F32 | Ty::F64) => {
                let source = self.int(operand, Reg::Rax)?;
                let double = to_ty == Ty::F64;
                let x = self.float_target(place);
                self.arm_asm()
                    .int_to_float(double, ty.is_signed(), x, source);
                self.finish_float(place, x, double)?;
                Ok(true)
            }
            CastKind::FloatToInt if matches!(to.size, 4 | 8) && matches!(ty, Ty::F32 | Ty::F64) => {
                let source = self.float(operand, Xmm(0))?;
                let (double, signed) = (ty == Ty::F64, to_ty.is_signed());
                let dst = self.target(place);
                self.arm_asm()
                    .float_to_int(double, signed, to.size == 8, dst, source);
                self.finish(place, dst, to.size, to.size == 8 || !signed)?;
                Ok(true)
            }
            CastKind::FloatToFloat
                if matches!(ty, Ty::F32 | Ty::F64) && matches!(to_ty, Ty::F32 | Ty::F64) =>
            {
                let mut source = self.float(operand, Xmm(0))?;
                let double = to_ty == Ty::F64;
                if ty != to_ty {
                    let x = self.float_target(place);
                    self.a.cvt_f_f(double, x, source);
                    source = x;
                } else if let Some(Held::Float(x, _)) = self.held(place) {
                    self.arm_asm().mov_f(double, x, source);
                }
                self.finish_float(place, source, double)?;
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    /// `-a` for a float.
    pub(crate) fn negate_float(&mut self, place: &Place, a: &Operand) -> Result<(), String> {
        let double = self.operand_ty(a) == Ty::F64;
        let from = self.float(a, Xmm(0))?;
        let to = self.float_target(place);
        self.arm_asm().fp1(0x1e214000, double, to, from);
        self.finish_float(place, to, double)
    }

    /// Copies a value to or from registers. `false` if neither side is in any.
    pub(crate) fn copy_held(&mut self, to: &Place, from: &Operand) -> Result<bool, String> {
        let target = self.home(to).filter(|_| to.is_local());
        let single = self.held(to);
        if let Operand::Constant(constant) = from {
            let ConstValue::Scalar(value) = constant.kind else {
                return Ok(false);
            };
            return Ok(match single {
                Some(Held::Int(part)) => {
                    let shift = 64 - part.size * 8;
                    let value = (value as u64) << shift;
                    let value = if part.signed {
                        ((value as i64) >> shift) as u64
                    } else {
                        value >> shift
                    };
                    self.a.mov_ri(part.reg, value);
                    true
                }
                Some(Held::Float(x, double)) => {
                    self.a.mov_ri(Reg::Rax, value as u64);
                    self.a.movq_to_xmm(double, x, Reg::Rax);
                    true
                }
                Some(Held::Vector(..)) | None => false,
            });
        }
        let from = from.place().unwrap();
        match (single, self.held(from)) {
            (Some(Held::Vector(to, _)), Some(Held::Vector(from, _))) => {
                self.arm_asm().mov_vector(to, from);
                return Ok(true);
            }
            (Some(Held::Float(to, double)), Some(Held::Float(from, _))) => {
                if to != from {
                    self.arm_asm().mov_f(double, to, from);
                }
                return Ok(true);
            }
            (Some(Held::Int(to)), Some(held)) => {
                self.load_held(to.reg, held, to.signed);
                return Ok(true);
            }
            (Some(Held::Float(..) | Held::Vector(..)), Some(held)) => {
                self.load_held(Reg::Rax, held, false);
                self.store_held(single.unwrap(), Reg::Rax);
                return Ok(true);
            }
            (Some(held), None) => {
                let source = self.place(from, crate::func::SRC)?;
                match held {
                    Held::Int(part) => {
                        self.load_ext(part.reg, source.mem(0), part.size, part.signed)
                    }
                    Held::Float(x, double) => self.a.load_f(double, x, source.mem(0)),
                    Held::Vector(x, bytes) => self.arm_asm().load_vector(x, source.mem(0), bytes),
                }
                return Ok(true);
            }
            (None, Some(held)) if target.is_none() => {
                let d = self.place(to, DEST)?;
                match held {
                    Held::Int(part) => {
                        let size = Size::from_bytes(part.size);
                        self.a.store(size, d.mem(0), part.reg);
                    }
                    Held::Float(x, double) => self.a.store_f(double, d.mem(0), x),
                    Held::Vector(x, bytes) => self.arm_asm().store_vector(d.mem(0), x, bytes),
                }
                return Ok(true);
            }
            _ => {}
        }
        let source = self.home(from).filter(|_| from.is_local());
        match (target, source) {
            (Some(Home::Two(a, b)), Some(Home::Two(c, d)))
                if same_shape(a, c) && same_shape(b, d) =>
            {
                // Both may use the same registers, the other way round.
                if a.reg == d.reg {
                    self.a.mov_rr(Size::B64, Reg::Rax, d.reg);
                    self.load_held(a.reg, Held::Int(c), a.signed);
                    self.load_held(b.reg, Held::Int(Part { reg: Reg::Rax, ..d }), b.signed);
                } else {
                    self.load_held(a.reg, Held::Int(c), a.signed);
                    self.load_held(b.reg, Held::Int(d), b.signed);
                }
                Ok(true)
            }
            (Some(Home::Two(a, b)), None) => {
                let source = self.place(from, crate::func::SRC)?;
                let at = source.mem(0);
                if at.base == a.reg {
                    self.load_part(b, at);
                    self.load_part(a, at);
                } else {
                    self.load_part(a, at);
                    self.load_part(b, at);
                }
                Ok(true)
            }
            (None, Some(home @ Home::Two(..))) => {
                let d = self.place(to, DEST)?;
                self.store_home(d.mem(0), home);
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    /// Makes a value from its parts right in its registers.
    pub(crate) fn aggregate_held(
        &mut self,
        to: &Place,
        operands: &[Operand],
        layout: &Layout,
    ) -> Result<bool, String> {
        let Some(home) = self.home(to).filter(|_| to.is_local()) else {
            return Ok(false);
        };
        if let Home::Vector(_, bytes) = home {
            for operand in operands {
                let ty = self.operand_ty(operand);
                if self.layout(ty)?.size == bytes {
                    return self.copy_held(to, operand);
                }
            }
            return Ok(false);
        }
        let mut found: [Option<(&Operand, Held)>; 2] = [None, None];
        for (i, operand) in operands.iter().enumerate() {
            let ty = self.operand_ty(operand);
            let size = self.layout(ty)?.size;
            if size == 0 {
                continue;
            }
            let offset = layout.field_offset(i) as i32;
            let matches = |part: &Part| (part.offset, part.size) == (offset, size);
            let (index, held) = match home {
                Home::One(a) if matches(&a) => (0, Held::Int(a)),
                Home::Two(a, _) if matches(&a) => (0, Held::Int(a)),
                Home::Two(_, b) if matches(&b) => (1, Held::Int(b)),
                Home::Float(x, double) if offset == 0 && ty.is_float() => {
                    (0, Held::Float(x, double))
                }
                _ => return Ok(false),
            };
            if self.layout(ty)?.size > 8 {
                return Ok(false);
            }
            found[index] = Some((operand, held));
        }
        let complete = match home {
            Home::Two(..) => found.iter().all(Option::is_some),
            _ => found[0].is_some(),
        };
        if !complete {
            return Ok(false);
        }
        // Operands that are pairs of something smaller go the general way.
        for (operand, _) in found.iter().flatten() {
            if let Some(place) = operand.place()
                && self.home(place).is_some()
                && self.held(place).is_none()
                && !place.projection.contains(&PlaceElem::Deref)
            {
                return Ok(false);
            }
        }
        match found {
            [Some((a, Held::Int(to_a))), Some((b, Held::Int(to_b)))]
                if !made_in_memory(a) && !made_in_memory(b) =>
            {
                // Write first what the other one doesn't read.
                let reads = |operand: &Operand, reg: Reg| {
                    operand.place().is_some_and(|place| {
                        let home = |local: Local| match self.loc[local.index()] {
                            Loc::Home(Home::One(a)) => a.reg == reg,
                            Loc::Home(Home::Two(a, b)) => a.reg == reg || b.reg == reg,
                            _ => false,
                        };
                        // Finding an element takes only the address of a slice.
                        let element = matches!(
                            place.projection.as_slice(),
                            [PlaceElem::Deref, PlaceElem::Index(_), ..]
                        );
                        let base = match self.loc[place.local.index()] {
                            Loc::Home(Home::Two(address, _)) if element => address.reg == reg,
                            _ => home(place.local),
                        };
                        base || place.projection.iter().any(
                            |element| matches!(element, PlaceElem::Index(local) if home(*local)),
                        )
                    })
                };
                let (a_free, b_free) = (!reads(b, to_a.reg), !reads(a, to_b.reg));
                if a_free {
                    self.load_part_of(to_a, a)?;
                    self.load_part_of(to_b, b)?;
                } else if b_free {
                    self.load_part_of(to_b, b)?;
                    self.load_part_of(to_a, a)?;
                } else {
                    self.load_scalar(a, Reg::Rax)?;
                    self.load_part_of(to_b, b)?;
                    self.store_held(Held::Int(to_a), Reg::Rax);
                }
            }
            [Some((a, Held::Int(to_a))), None] => self.load_part_of(to_a, a)?,
            [Some((a, to_a)), Some((b, to_b))] => {
                self.load_scalars([(a, Reg::Rax), (b, Reg::Rdx)])?;
                self.store_held(to_a, Reg::Rax);
                self.store_held(to_b, Reg::Rdx);
            }
            [Some((a, to_a)), None] => {
                if let Held::Float(x, _) = to_a {
                    self.load_float(a, x)?;
                } else {
                    self.load_scalar(a, Reg::Rax)?;
                    self.store_held(to_a, Reg::Rax);
                }
            }
            _ => unreachable!(),
        }
        Ok(true)
    }

    /// Writes an operand to a part of a place. `false` if that takes a copy first.
    pub(crate) fn store_part(
        &mut self,
        place: &Place,
        offset: i32,
        operand: &Operand,
        size: u64,
    ) -> Result<bool, String> {
        if size == 0 {
            return Ok(true);
        }
        if let Some(from) = operand.place() {
            match self.held(from) {
                Some(Held::Int(part)) => {
                    let d = self.place(place, DEST)?;
                    let size = Size::from_bytes(part.size);
                    self.a.store(size, d.mem(offset), part.reg);
                    return Ok(true);
                }
                Some(Held::Float(x, double)) => {
                    let d = self.place(place, DEST)?;
                    self.a.store_f(double, d.mem(offset), x);
                    return Ok(true);
                }
                Some(Held::Vector(x, bytes)) => {
                    let d = self.place(place, DEST)?;
                    self.arm_asm().store_vector(d.mem(offset), x, bytes);
                    return Ok(true);
                }
                None => {}
            }
            if from.is_local()
                && let Some(home @ Home::Two(..)) = self.home(from)
            {
                let d = self.place(place, DEST)?;
                self.store_home(d.mem(offset), home);
                return Ok(true);
            }
        }
        if matches!(size, 1 | 2 | 4 | 8) {
            self.load_scalar(operand, Reg::Rax)?;
            let d = self.place(place, DEST)?;
            self.store_sized(d.mem(offset), Reg::Rax, size);
            return Ok(true);
        }
        Ok(false)
    }

    /// Loads a scalar into the register of a part.
    fn load_part_of(&mut self, part: Part, operand: &Operand) -> Result<(), String> {
        self.load_scalar(operand, part.reg)?;
        if self.operand_ty(operand).is_signed() != part.signed {
            self.extend(part.reg, part.reg, part.size, part.signed);
        }
        Ok(())
    }

    /// Whether the parts of an argument can go to their registers right before the call,
    /// without disturbing any other register.
    pub(crate) fn is_direct(&self, operand: &Operand) -> bool {
        match operand {
            Operand::Constant(constant) => {
                matches!(constant.kind, ConstValue::Scalar(_)) && !constant.ty.is_float()
            }
            Operand::Copy(place) | Operand::Move(place) => {
                self.within(self.tys[place.local.index()], &place.projection)
                    .is_some()
                    && match self.loc[place.local.index()] {
                        Loc::Stack(_) => true,
                        Loc::Home(home) => {
                            place.is_local() && !matches!(home, Home::Float(..))
                                || self.held(place).is_some()
                        }
                        _ => false,
                    }
            }
        }
    }

    /// Whether one register or memory has all of a piece of a direct argument. C passes both
    /// fields of `struct { int a, b; }` in one register, and they can have one each here.
    pub(crate) fn holds_piece(&self, operand: &Operand, offset: i32, size: u64) -> bool {
        let (Operand::Copy(place) | Operand::Move(place)) = operand else {
            return true;
        };
        let parts = match self.loc[place.local.index()] {
            Loc::Home(Home::One(a)) if place.is_local() => [Some(a), None],
            Loc::Home(Home::Two(a, b)) if place.is_local() => [Some(a), Some(b)],
            Loc::Home(Home::Vector(_, bytes)) => return is_half(bytes, offset, size),
            _ => return true,
        };
        let inside = |part: &Part| (offset..offset + size as i32).contains(&part.offset);
        let mut found = parts.into_iter().flatten().filter(inside);
        found.next().is_some_and(|part| part.offset == offset) && found.next().is_none()
    }

    /// Loads `size` bytes at an offset of a direct argument.
    pub(crate) fn load_direct(
        &mut self,
        operand: &Operand,
        offset: i32,
        size: u64,
        class: ArgReg,
    ) -> Result<(), String> {
        let place = match operand {
            Operand::Constant(constant) => {
                let (ConstValue::Scalar(value), ArgReg::Int(reg)) = (&constant.kind, class) else {
                    return Err("argument in the wrong kind of register".into());
                };
                let value = (value >> (offset * 8)) as u64;
                let value = if size >= 8 {
                    value
                } else {
                    value & ((1 << (size * 8)) - 1)
                };
                self.a.mov_ri(reg, value);
                return Ok(());
            }
            Operand::Copy(place) | Operand::Move(place) => place,
        };
        let part = match self.loc[place.local.index()] {
            Loc::Stack(slot) => {
                let ty = self.tys[place.local.index()];
                let (start, ..) = self
                    .within(ty, &place.projection)
                    .ok_or("direct argument")?;
                let at = mem(Reg::Rbp, slot + start + offset);
                match class {
                    ArgReg::Int(reg) => self.load_sized(reg, at, size),
                    ArgReg::Float(x) => self.a.load_f(size == 8, x, at),
                }
                return Ok(());
            }
            Loc::Home(Home::Two(a, _)) if place.is_local() && a.offset == offset => Held::Int(a),
            Loc::Home(Home::Two(_, b)) if place.is_local() && b.offset == offset => Held::Int(b),
            _ => self.held(place).ok_or("direct argument")?,
        };
        match (part, class) {
            (part @ Held::Int(_), ArgReg::Int(reg)) => self.load_held(reg, part, false),
            (Held::Float(from, double), ArgReg::Float(x)) => {
                if from != x {
                    self.arm_asm().mov_f(double, x, from);
                }
            }
            (Held::Float(from, double), ArgReg::Int(reg)) => {
                self.a.movq_from_xmm(double, reg, from)
            }
            (Held::Int(part), ArgReg::Float(x)) => self.a.movq_to_xmm(part.size == 8, x, part.reg),
            (Held::Vector(from, _), ArgReg::Int(reg)) => {
                self.arm_asm().load_half(reg, from, offset == 8);
            }
            (Held::Vector(from, _), ArgReg::Float(x)) => {
                self.arm_asm().move_half(x, from, offset == 8);
            }
        }
        Ok(())
    }

    /// Stores a piece of a value that came in a register. `false` if the home has no such part.
    pub(crate) fn receive(&mut self, home: Home, offset: i32, size: u64, from: ArgReg) -> bool {
        let part = match home {
            Home::Vector(x, bytes) if is_half(bytes, offset, size) => {
                let value = match from {
                    ArgReg::Int(reg) => reg,
                    ArgReg::Float(from) if offset == 0 => {
                        self.arm_asm().mov_vector(x, from);
                        return true;
                    }
                    ArgReg::Float(from) => {
                        self.a.movq_from_xmm(true, Reg::Rax, from);
                        Reg::Rax
                    }
                };
                match offset {
                    0 => self.a.movq_to_xmm(true, x, value),
                    _ => self.arm_asm().insert_upper(x, value),
                }
                return true;
            }
            Home::One(a) | Home::Two(a, _) if (a.offset, a.size) == (offset, size) => Held::Int(a),
            Home::Two(_, b) if (b.offset, b.size) == (offset, size) => Held::Int(b),
            Home::Float(x, double) if offset == 0 && size == if double { 8 } else { 4 } => {
                Held::Float(x, double)
            }
            _ => return false,
        };
        match (part, from) {
            (held, ArgReg::Int(reg)) => self.store_held(held, reg),
            (Held::Float(x, double), ArgReg::Float(from)) => self.arm_asm().mov_f(double, x, from),
            (Held::Vector(..), ArgReg::Float(_)) => unreachable!(),
            (Held::Int(part), ArgReg::Float(from)) => {
                self.a.movq_from_xmm(part.size == 8, part.reg, from)
            }
        }
        true
    }
}

/// Whether loading an operand can use any register, even in a call.
fn made_in_memory(operand: &Operand) -> bool {
    matches!(operand, Operand::Constant(constant)
        if !matches!(constant.kind, ConstValue::Scalar(_) | ConstValue::ZeroSized))
}

fn same_shape(a: Part, b: Part) -> bool {
    (a.offset, a.size) == (b.offset, b.size)
}

/// A register that passes (a part of) a value.
#[derive(Clone, Copy)]
pub(crate) enum ArgReg {
    Int(Reg),
    Float(Xmm),
}
