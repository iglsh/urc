//! The functions of LLVM that `core::arch::aarch64` gets most instructions from. Their names have
//! an operation and shapes of vectors, like in `llvm.aarch64.neon.smaxp.v16i8`, and that's most
//! of what makes the encoding of an instruction, too.

use crate::aarch64::reg;
use crate::func::{DEST, FnGen};
use crate::machine::{Reg, Xmm};
use crate::scalar::Held;
use crate::vector::{FIRST, SECOND, THIRD};
use urc_mir::mir::*;
use urc_ty::Ty;

/// Turns an instruction on vectors into the one on a scalar.
const SCALAR: u32 = 0x50000000;
/// For what has to be in registers that follow each other. The emitter needs none of these.
const TABLE: u8 = 2;

/// `v16i8` has 16 lanes of 8 bits, and `i32` is a scalar: it has none.
#[derive(Clone, Copy, PartialEq)]
struct Shape {
    lanes: u32,
    bits: u32,
    float: bool,
}

impl Shape {
    fn parse(name: &str) -> Option<Shape> {
        let (lanes, rest) = match name.strip_prefix('v') {
            Some(rest) => {
                let end = rest.find(|c: char| !c.is_ascii_digit())?;
                (rest[..end].parse().ok()?, &rest[end..])
            }
            None => (0, name),
        };
        let float = rest.starts_with('f');
        let bits = rest.strip_prefix(['i', 'f'])?.parse().ok()?;
        matches!(bits, 8 | 16 | 32 | 64).then_some(Shape { lanes, bits, float })
    }

    /// Whether instructions for scalars take it, which those for vectors don't.
    fn is_scalar(self) -> bool {
        self.lanes == 0 || (self.lanes, self.bits) == (1, 64)
    }

    /// The bits for the size of the lanes, and for all 16 bytes.
    fn lane(self) -> u32 {
        match self.float {
            true => u32::from(self.bits == 64) << 22,
            false => (self.bits / 8).trailing_zeros() << 22,
        }
    }

    fn q(self) -> u32 {
        u32::from(self.lanes * self.bits == 128) << 30
    }

    /// The bits of an instruction that takes this shape.
    fn whole(self) -> u32 {
        match self.is_scalar() {
            true => self.lane() | SCALAR,
            false => self.lane() | self.q(),
        }
    }
}

/// What an instruction does with its arguments besides taking them in order.
#[derive(Clone, Copy, PartialEq)]
enum Form {
    Plain,
    /// Writes over the first argument, which it takes from there.
    Over,
    /// The last argument is a constant, for these bits.
    Immediate(u32),
    OverImmediate(u32),
    /// The same with a distance to shift to the left or right, for lanes of so many bits.
    Left(u32),
    Right(u32),
    OverLeft(u32),
    OverRight(u32),
}

/// Whether a function of LLVM is one of the instructions here.
pub(crate) fn is_instruction(symbol: &str) -> bool {
    ["llvm.aarch64.neon.", "llvm.aarch64.crypto."]
        .iter()
        .any(|prefix| symbol.starts_with(prefix))
        || conversion(symbol).is_some()
}

/// The functions that aren't just for this architecture.
fn conversion(symbol: &str) -> Option<u32> {
    let (name, shape) = symbol.strip_prefix("llvm.")?.rsplit_once('.')?;
    let shape = Shape::parse(shape).filter(|shape| shape.float && shape.bits >= 32)?;
    let single = shape.is_scalar();
    let double = shape.lane();
    Some(match name.split_once(".sat.").map_or(name, |name| name.0) {
        "fptosi" => 0x0ea1b800 | shape.whole(),
        "fptoui" => 0x2ea1b800 | shape.whole(),
        "nearbyint" if single => 0x1e27c000 | double,
        "nearbyint" => 0x2ea19800 | shape.whole(),
        "roundeven" if single => 0x1e244000 | double,
        "roundeven" => 0x0e218800 | shape.whole(),
        _ => return None,
    })
}

fn crypto(name: &str) -> Option<(u32, Form)> {
    use Form::*;
    Some(match name {
        "aese" => (0x4e284800, Over),
        "aesd" => (0x4e285800, Over),
        "aesmc" => (0x4e286800, Plain),
        "aesimc" => (0x4e287800, Plain),
        "sha1c" => (0x5e000000, Over),
        "sha1p" => (0x5e001000, Over),
        "sha1m" => (0x5e002000, Over),
        "sha1su0" => (0x5e003000, Over),
        "sha1h" => (0x5e280800, Plain),
        "sha1su1" => (0x5e281800, Over),
        "sha256h" => (0x5e004000, Over),
        "sha256h2" => (0x5e005000, Over),
        "sha256su0" => (0x5e282800, Over),
        "sha256su1" => (0x5e006000, Over),
        "sha512h" => (0xce608000, Over),
        "sha512h2" => (0xce608400, Over),
        "sha512su0" => (0xcec08000, Over),
        "sha512su1" => (0xce608800, Over),
        "rax1" => (0xce608c00, Plain),
        "xar" => (0xce800000, Immediate(10)),
        "sm3partw1" => (0xce60c000, Over),
        "sm3partw2" => (0xce60c400, Over),
        "sm3ss1" => (0xce400000, Plain),
        "sm3tt1a" => (0xce408000, OverImmediate(12)),
        "sm3tt1b" => (0xce408400, OverImmediate(12)),
        "sm3tt2a" => (0xce408800, OverImmediate(12)),
        "sm3tt2b" => (0xce408c00, OverImmediate(12)),
        "sm4e" => (0xcec08400, Over),
        "sm4ekey" => (0xce60c800, Plain),
        _ => match name.split_once('.')?.0 {
            "eor3s" | "eor3u" => (0xce000000, Plain),
            "bcaxs" | "bcaxu" => (0xce200000, Plain),
            _ => return None,
        },
    })
}

/// The instruction for an operation, without its registers.
fn neon(operation: &str, shapes: &[Shape]) -> Option<(u32, Form)> {
    use Form::*;
    match operation {
        "pmull64" => return Some((0x0ee0e000, Plain)),
        "sqdmulls.scalar" => return Some((0x5ea0d000, Plain)),
        _ => {}
    }
    let (to, from) = (*shapes.first()?, *shapes.last()?);
    let same = [
        ("shadd", 0x0e200400),
        ("uhadd", 0x2e200400),
        ("sqadd", 0x0e200c00),
        ("uqadd", 0x2e200c00),
        ("srhadd", 0x0e201400),
        ("urhadd", 0x2e201400),
        ("shsub", 0x0e202400),
        ("uhsub", 0x2e202400),
        ("sqsub", 0x0e202c00),
        ("uqsub", 0x2e202c00),
        ("sshl", 0x0e204400),
        ("ushl", 0x2e204400),
        ("sqshl", 0x0e204c00),
        ("uqshl", 0x2e204c00),
        ("srshl", 0x0e205400),
        ("urshl", 0x2e205400),
        ("sqrshl", 0x0e205c00),
        ("uqrshl", 0x2e205c00),
        ("sabd", 0x0e207400),
        ("uabd", 0x2e207400),
        ("pmul", 0x2e209c00),
        ("smaxp", 0x0e20a400),
        ("umaxp", 0x2e20a400),
        ("sminp", 0x0e20ac00),
        ("uminp", 0x2e20ac00),
        ("sqdmulh", 0x0e20b400),
        ("sqrdmulh", 0x2e20b400),
        ("addp", 0x0e20bc00),
        ("cls", 0x0e204800),
        ("sqabs", 0x0e207800),
        ("sqneg", 0x2e207800),
        ("abs", 0x0e20b800),
        ("urecpe", 0x0ea1c800),
        ("ursqrte", 0x2ea1c800),
    ];
    let same_float = [
        ("fmaxnmp", 0x2e20c400),
        ("faddp", 0x2e20d400),
        ("fmaxp", 0x2e20f400),
        ("fminnmp", 0x2ea0c400),
        ("fminp", 0x2ea0f400),
        ("fabd", 0x2ea0d400),
        ("fmulx", 0x0e20dc00),
        ("frecps", 0x0e20fc00),
        ("frsqrts", 0x0ea0fc00),
        ("facge", 0x2e20ec00),
        ("facgt", 0x2ea0ec00),
        ("frecpe", 0x0ea1d800),
        ("frsqrte", 0x2ea1d800),
        ("frecpx", 0x0ea1f800),
        ("frint32z", 0x0e21e800),
        ("frint32x", 0x2e21e800),
        ("frint64z", 0x0e21f800),
        ("frint64x", 0x2e21f800),
        ("fcvtns", 0x0e21a800),
        ("fcvtnu", 0x2e21a800),
        ("fcvtms", 0x0e21b800),
        ("fcvtmu", 0x2e21b800),
        ("fcvtas", 0x0e21c800),
        ("fcvtau", 0x2e21c800),
        ("fcvtps", 0x0ea1a800),
        ("fcvtpu", 0x2ea1a800),
    ];
    // On a vector, on a scalar, and of all lanes: a pair, or four.
    let extremes = [
        ("fmax", 0x0e20f400, 0x1e204800, 0x2e30f800),
        ("fmin", 0x0ea0f400, 0x1e205800, 0x2eb0f800),
        ("fmaxnm", 0x0e20c400, 0x1e206800, 0x2e30c800),
        ("fminnm", 0x0ea0c400, 0x1e207800, 0x2eb0c800),
    ];
    let find = |table: &[(&str, u32)]| {
        let mut found = table.iter().filter(|(name, _)| *name == operation);
        found.next().map(|(_, opcode)| *opcode)
    };
    if from.float || to.float {
        if from.bits < 32 || to.bits < 32 {
            return None;
        }
        for (name, vector, scalar, across) in extremes {
            if operation == name {
                return Some(match to.is_scalar() {
                    true => (scalar | to.lane(), Plain),
                    false => (vector | to.whole(), Plain),
                });
            }
            if operation.strip_suffix('v') == Some(name) {
                return Some(match from.lanes {
                    2 => (across | SCALAR | from.lane(), Plain),
                    _ => (across | from.whole(), Plain),
                });
            }
        }
        if let Some(opcode) = find(&same_float) {
            return (to.bits == from.bits).then_some((opcode | from.whole(), Plain));
        }
        let fixed = |opcode: u32| {
            let size = if to.is_scalar() { SCALAR } else { to.q() };
            (opcode | size, Right(to.bits))
        };
        return Some(match operation {
            "faddv" if from.lanes == 2 => (0x7e30d800 | from.lane(), Plain),
            "fcvtxn" if to.is_scalar() => (0x7e616800, Plain),
            "fcvtxn" => (0x2e616800, Plain),
            "vcvtfxs2fp" => fixed(0x0f00e400),
            "vcvtfxu2fp" => fixed(0x2f00e400),
            "vcvtfp2fxs" => fixed(0x0f00fc00),
            "vcvtfp2fxu" => fixed(0x2f00fc00),
            _ => {
                let size = to.q() | (to.bits / 8).trailing_zeros() << 22;
                match operation {
                    "vcmla.rot0" => (0x2e00c400 | size, Over),
                    "vcmla.rot90" => (0x2e00cc00 | size, Over),
                    "vcmla.rot180" => (0x2e00d400 | size, Over),
                    "vcmla.rot270" => (0x2e00dc00 | size, Over),
                    "vcadd.rot90" => (0x2e00e400 | size, Plain),
                    "vcadd.rot270" => (0x2e00f400 | size, Plain),
                    _ => return None,
                }
            }
        });
    }
    if let Some(opcode) = find(&same) {
        return Some((opcode | to.whole(), Plain));
    }
    let half = if to.is_scalar() { SCALAR } else { 0 };
    let narrow = |opcode: u32| (opcode | to.lane() | half, Plain);
    let shift = |opcode: u32| (opcode | half, Right(to.bits));
    let wide = |opcode: u32| Some((opcode | (to.bits / 16).trailing_zeros() << 22, Plain));
    let shifted = if to.is_scalar() { SCALAR } else { to.q() };
    Some(match operation {
        "suqadd" => (0x0e203800 | to.whole(), Over),
        "usqadd" => (0x2e203800 | to.whole(), Over),
        "sqrdmlah" => (0x2e008400 | to.whole(), Over),
        "sqrdmlsh" => (0x2e008c00 | to.whole(), Over),
        "saddlp" => (0x0e202800 | from.whole(), Plain),
        "uaddlp" => (0x2e202800 | from.whole(), Plain),
        // A pair has the instruction above.
        "saddlv" if from.lanes == 2 => (0x0e202800 | from.whole(), Plain),
        "uaddlv" if from.lanes == 2 => (0x2e202800 | from.whole(), Plain),
        "saddlv" => (0x0e303800 | from.whole(), Plain),
        "uaddlv" => (0x2e303800 | from.whole(), Plain),
        "sqxtn" | "scalar.sqxtn" => narrow(0x0e214800),
        "uqxtn" | "scalar.uqxtn" => narrow(0x2e214800),
        "sqxtun" | "scalar.sqxtun" => narrow(0x2e212800),
        "raddhn" => narrow(0x2e204000),
        "rsubhn" => narrow(0x2e206000),
        "sqdmull" => return wide(0x0e20d000),
        "pmull" => return wide(0x0e20e000),
        "sdot" => (0x0e809400 | to.q(), Over),
        "udot" => (0x2e809400 | to.q(), Over),
        "usdot" => (0x0e809c00 | to.q(), Over),
        "smmla" => (0x4e80a400, Over),
        "ummla" => (0x6e80a400, Over),
        "usmmla" => (0x4e80ac00, Over),
        "rshrn" => shift(0x0f008c00),
        "sqshrn" => shift(0x0f009400),
        "uqshrn" => shift(0x2f009400),
        "sqrshrn" => shift(0x0f009c00),
        "uqrshrn" => shift(0x2f009c00),
        "sqshrun" => shift(0x2f008400),
        "sqrshrun" => shift(0x2f008c00),
        "sqshlu" => (0x2f006400 | shifted, Left(to.bits)),
        "vsli" => (0x2f005400 | shifted, OverLeft(to.bits)),
        "vsri" => (0x2f004400 | shifted, OverRight(to.bits)),
        _ => return None,
    })
}

impl FnGen<'_, '_, '_> {
    /// Calls a function of LLVM that is an instruction. `false` if it isn't known here.
    pub(crate) fn neon_call(
        &mut self,
        symbol: &str,
        args: &[Operand],
        dest: &Place,
    ) -> Result<bool, String> {
        if symbol == "llvm.prefetch.p0" {
            return Ok(true);
        }
        if symbol == "llvm.aarch64.fjcvtzs" {
            let from = self.neon_operand(&args[0], FIRST)?;
            self.arm_asm()
                .emit(0x1e7e0000 | (from.0 as u32) << 5 | reg(Reg::Rax));
            self.store_result(dest, 4)?;
            return Ok(true);
        }
        if let Some(opcode) = conversion(symbol) {
            return self.neon_instruction(opcode, Form::Plain, args, dest);
        }
        let Some(name) = symbol.strip_prefix("llvm.aarch64.") else {
            return Ok(false);
        };
        if let Some(name) = name.strip_prefix("crypto.") {
            return match crypto(name) {
                Some((opcode, form)) => self.neon_instruction(opcode, form, args, dest),
                None => Ok(false),
            };
        }
        let Some(name) = name.strip_prefix("neon.") else {
            return Ok(false);
        };
        let mut operation = String::new();
        let mut shapes = Vec::new();
        for part in name.split('.') {
            if let Some(shape) = Shape::parse(part) {
                shapes.push(shape);
            } else if part != "p0" {
                if !operation.is_empty() {
                    operation.push('.');
                }
                operation.push_str(part);
            }
        }
        if let Some(&shape) = shapes.first() {
            if operation == "faddv" && shapes.last().is_some_and(|from| from.lanes == 4) {
                let from = self.neon_operand(&args[0], FIRST)?;
                let asm = self.arm_asm();
                asm.vector(0x6e20d400, FIRST, from, Some(from));
                asm.vector(0x7e30d800, FIRST, FIRST, None);
                self.neon_result(dest, FIRST)?;
                return Ok(true);
            }
            if self.neon_table(&operation, shape, args, dest)?
                || self.neon_memory(&operation, shape, args, dest)?
            {
                return Ok(true);
            }
        }
        match neon(&operation, &shapes) {
            Some((opcode, form)) => self.neon_instruction(opcode, form, args, dest),
            None => Ok(false),
        }
    }

    fn neon_instruction(
        &mut self,
        mut opcode: u32,
        form: Form,
        args: &[Operand],
        dest: &Place,
    ) -> Result<bool, String> {
        let (over, values) = match form {
            Form::Plain => (false, args.len()),
            Form::Over => (true, args.len()),
            Form::Immediate(_) | Form::Left(_) | Form::Right(_) => (false, args.len() - 1),
            _ => (true, args.len() - 1),
        };
        if let Some(last) = args.get(values) {
            let value = self.known_constant(last)?;
            let allowed = match form {
                Form::Left(bits) | Form::OverLeft(bits) => 0..=bits - 1,
                Form::Right(bits) | Form::OverRight(bits) => 1..=bits,
                _ => 0..=63,
            };
            if !allowed.contains(&value) {
                return Err(format!("argument {value} is out of range"));
            }
            opcode |= match form {
                Form::Immediate(at) | Form::OverImmediate(at) => value << at,
                Form::Left(bits) | Form::OverLeft(bits) => (bits + value) << 16,
                Form::Right(bits) | Form::OverRight(bits) => (2 * bits - value) << 16,
                Form::Plain | Form::Over => 0,
            };
        }
        let scratch = [FIRST, SECOND, THIRD];
        let mut registers = [Xmm(0); 3];
        for ((arg, scratch), register) in args[..values].iter().zip(scratch).zip(&mut registers) {
            *register = self.neon_operand(arg, scratch)?;
        }
        let fields: &[u32] = if over { &[5, 16] } else { &[5, 16, 10] };
        let operands = &registers[usize::from(over)..values];
        for (register, at) in operands.iter().zip(fields) {
            opcode |= (register.0 as u32) << at;
        }
        let to = match (over, dest.is_local().then(|| self.held(dest)).flatten()) {
            (false, Some(Held::Vector(x, _) | Held::Float(x, _))) => x,
            _ => FIRST,
        };
        let asm = self.arm_asm();
        if over {
            asm.mov_vector(FIRST, registers[0]);
        }
        asm.emit(opcode | to.0 as u32);
        self.neon_result(dest, to)?;
        Ok(true)
    }

    /// Lanes looked up in up to four vectors.
    fn neon_table(
        &mut self,
        operation: &str,
        shape: Shape,
        args: &[Operand],
        dest: &Place,
    ) -> Result<bool, String> {
        let (count, extends) = match (operation.strip_prefix("tbl"), operation.strip_prefix("tbx"))
        {
            (Some(count), _) => (count, false),
            (_, Some(count)) => (count, true),
            _ => return Ok(false),
        };
        let count: usize = count.parse().map_err(|_| "table of vectors")?;
        let mut args = args.iter();
        if extends {
            self.neon_move(args.next().unwrap(), FIRST)?;
        }
        for (arg, register) in args.by_ref().take(count).zip(TABLE..) {
            self.neon_move(arg, Xmm(register))?;
        }
        let index = self.neon_operand(args.next().ok_or("index of a table")?, SECOND)?;
        let opcode = shape.q() | (count as u32 - 1) << 13 | u32::from(extends) << 12;
        self.arm_asm()
            .vector(0x0e000000 | opcode, FIRST, Xmm(TABLE), Some(index));
        self.neon_result(dest, FIRST)?;
        Ok(true)
    }

    /// Loads and stores of several vectors, whose lanes may alternate in memory.
    fn neon_memory(
        &mut self,
        operation: &str,
        shape: Shape,
        args: &[Operand],
        dest: &Place,
    ) -> Result<bool, String> {
        let load = operation.starts_with("ld");
        if !load && !operation.starts_with("st") {
            return Ok(false);
        }
        let size = (shape.bits / 8).trailing_zeros();
        let (count, opcode, lane) = match &operation[2..] {
            // Lanes can't alternate where there is only one.
            "2" if shape.lanes == 1 => (2, 0x0c00a000, false),
            "3" if shape.lanes == 1 => (3, 0x0c006000, false),
            "4" if shape.lanes == 1 => (4, 0x0c002000, false),
            "2" => (2, 0x0c008000, false),
            "3" => (3, 0x0c004000, false),
            "4" => (4, 0x0c000000, false),
            "1x2" => (2, 0x0c00a000, false),
            "1x3" => (3, 0x0c006000, false),
            "1x4" => (4, 0x0c002000, false),
            "2r" => (2, 0x0d20c000, false),
            "3r" => (3, 0x0d00e000, false),
            "4r" => (4, 0x0d20e000, false),
            "2lane" => (2, 0x0d200000, true),
            "3lane" => (3, 0x0d002000, true),
            "4lane" => (4, 0x0d202000, true),
            _ => return Ok(false),
        };
        let mut opcode = opcode | u32::from(load) << 22;
        let mut args = args.iter();
        if lane || !load {
            for (arg, register) in args.by_ref().take(count).zip(TABLE..) {
                self.neon_move(arg, Xmm(register))?;
            }
        }
        if lane {
            let lane = self.known_constant(args.next().ok_or("lane of a vector")?)?;
            // Where it is in bytes makes the bits `Q`, `S` and `size`, from the top.
            let at = (lane % shape.lanes) << size;
            opcode |= (at >> 3) << 30 | (at >> 2 & 1) << 12 | (at & 3) << 10;
            opcode |= match size {
                0 => 0,
                1 => 2 << 13,
                2 => 4 << 13,
                _ => 4 << 13 | 1 << 10,
            };
        } else {
            opcode |= shape.q() | size << 10;
        }
        self.load_scalar(args.next().ok_or("address of vectors")?, Reg::Rax)?;
        self.arm_asm()
            .emit(opcode | reg(Reg::Rax) << 5 | TABLE as u32);
        if load {
            let to = self.place(dest, DEST)?;
            let bytes = u64::from(shape.lanes * shape.bits / 8);
            for (index, register) in (TABLE..).take(count).enumerate() {
                let at = to.mem((index as u64 * bytes) as i32);
                self.arm_asm().store_vector(at, Xmm(register), bytes);
            }
        }
        Ok(true)
    }

    /// A register with a vector or scalar: its own, or `scratch`.
    fn neon_operand(&mut self, operand: &Operand, scratch: Xmm) -> Result<Xmm, String> {
        if let Some(Held::Float(x, _)) = operand.place().and_then(|place| self.held(place)) {
            return Ok(x);
        }
        let ty = self.operand_ty(operand);
        if let Some(bytes) = self.vector_bytes(ty) {
            return self.vector_operand(operand, bytes, scratch);
        }
        self.load_scalar(operand, Reg::Rax)?;
        self.a.movq_to_xmm(true, scratch, Reg::Rax);
        Ok(scratch)
    }

    fn neon_move(&mut self, operand: &Operand, to: Xmm) -> Result<(), String> {
        let from = self.neon_operand(operand, to)?;
        self.arm_asm().mov_vector(to, from);
        Ok(())
    }

    fn neon_result(&mut self, dest: &Place, from: Xmm) -> Result<(), String> {
        let ty = self.mono(urc_mir::mono::place_ty(self.cx.tcx, &self.body, dest));
        if let Some(bytes) = self.vector_bytes(ty) {
            return self.vector_result(dest, from, bytes);
        }
        if let Ty::F32 | Ty::F64 = ty {
            if let Some(Held::Float(x, double)) = self.held(dest) {
                self.arm_asm().mov_f(double, x, from);
            }
            return self.finish_float(dest, from, ty == Ty::F64);
        }
        self.a.movq_from_xmm(true, Reg::Rax, from);
        let size = self.layout(ty)?.size;
        self.store_result(dest, size)
    }

    /// A constant that may have been converted before, or that all lanes of a vector have.
    fn known_constant(&mut self, operand: &Operand) -> Result<u32, String> {
        let Some(place) = operand.place() else {
            let ty = self.operand_ty(operand);
            return match self.simd_shape(ty) {
                Ok((_, _, size)) => {
                    let image = self.constant_vector(operand)?;
                    let mut bytes = [0; 4];
                    let size = size.min(4) as usize;
                    bytes[..size].copy_from_slice(&image[..size]);
                    Ok(u32::from_le_bytes(bytes))
                }
                Err(_) => Ok(self.constant_bits(operand)? as u32),
            };
        };
        let body = self.body.clone();
        let mut values = body.blocks.iter().flat_map(|block| &block.stmts);
        let value = values.find_map(|statement| match &statement.kind {
            StatementKind::Assign(to, Rvalue::Use(from) | Rvalue::Cast(_, from, _))
                if to == place =>
            {
                Some(from)
            }
            _ => None,
        });
        self.known_constant(value.ok_or("argument must be constant")?)
    }
}
