//! Baseline ARMv8-A encoder. Works on Apple Silicon without CPU-specific ISA
//! extensions. x16 and x17 are private scratch registers; x18 is never touched.
use crate::machine::{Alu, Cond, Label, Mem, Reg, Reloc, Shift, Size, Xmm};
use crate::x86_64::asm::RelocKind;
use urc_span::Symbol as Name;

#[cfg(test)]
mod range_tests {
    use super::*;

    #[test]
    fn call_veneers_deduplicate_and_keep_other_relocations() {
        let mut code = [0x9400_0000u32, 0x9400_0000, 0x9000_0000, 0xd65f_03c0]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect();
        let mut relocs: Vec<_> = [0, 4]
            .into_iter()
            .map(|offset| Reloc {
                offset,
                symbol: "callee".into(),
                kind: RelocKind::ArmBranch26,
                addend: 0,
            })
            .collect();
        relocs.push(Reloc {
            offset: 8,
            symbol: "data".into(),
            kind: RelocKind::ArmGotPage21,
            addend: 0,
        });
        extend_call_range(&mut code, &mut relocs).unwrap();
        assert_eq!(code.len(), 28);
        assert_eq!(
            u32::from_le_bytes(code[0..4].try_into().unwrap()),
            0x9400_0004
        );
        assert_eq!(
            u32::from_le_bytes(code[4..8].try_into().unwrap()),
            0x9400_0003
        );
        assert_eq!(relocs.len(), 3);
        assert_eq!(
            (relocs[0].offset, relocs[0].kind),
            (16, RelocKind::ArmGotPage21)
        );
        assert_eq!(
            (relocs[1].offset, relocs[1].kind),
            (20, RelocKind::ArmGotPageOff12)
        );
        assert_eq!(
            (relocs[2].offset, relocs[2].kind),
            (8, RelocKind::ArmGotPage21)
        );
        assert_eq!(relocs[2].symbol, "data");
    }

    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    #[test]
    fn long_conditions_and_veneers_execute_local_and_imported_calls() {
        use crate::elf::{Object, Section, SymKind, Symbol};
        use crate::machine::Asm;
        use std::process::Command;
        use urc_span::target::Arch;
        let mut caller = Asm::new(Arch::Aarch64);
        let frame = caller.prologue();
        caller.patch_frame(frame, 0);
        let distant = caller.new_label();
        caller.mov_ri(Reg::Rax, 0);
        caller.alu_ri(Alu::Cmp, Size::B64, Reg::Rax, 0);
        caller.jcc(Cond::E, distant);
        caller.mov_ri(Reg::Rax, 99);
        caller.epilogue();
        // Unreachable padding forces B.cond beyond its +/-1 MiB range.
        if let Asm::Arm(arm) = &mut caller {
            arm.code.resize(1_100_000, 0);
        }
        caller.bind(distant);
        caller.mov_ri(Reg::Rax, (-42i64) as u64);
        caller.call_sym(Name::intern("abs"));
        caller.call_sym(Name::intern("helper"));
        caller.alu_ri(Alu::Sub, Size::B64, Reg::Rax, 43);
        caller.epilogue();
        caller.finish();
        let (mut code, mut relocs) = caller.parts();
        extend_call_range(&mut code, &mut relocs).unwrap();
        let mut object = Object {
            text_align: 16,
            ..Object::default()
        };
        object.symbols.push(Symbol {
            name: "main".into(),
            section: Section::Text,
            offset: 0,
            size: code.len() as u64,
            global: true,
            kind: SymKind::Func,
        });
        object.text = code;
        object.relocs = relocs.into_iter().map(|r| (Section::Text, r)).collect();
        while object.text.len() % 16 != 0 {
            object.text.push(0);
        }
        let offset = object.text.len() as u64;
        let mut helper = Asm::new(Arch::Aarch64);
        let frame = helper.prologue();
        helper.patch_frame(frame, 0);
        helper.alu_ri(Alu::Add, Size::B64, Reg::Rax, 1);
        helper.epilogue();
        helper.finish();
        let (code, _) = helper.parts();
        object.text.extend_from_slice(&code);
        object.symbols.push(Symbol {
            name: "helper".into(),
            section: Section::Text,
            offset,
            size: code.len() as u64,
            global: false,
            kind: SymKind::Func,
        });
        object.symbols.push(Symbol {
            name: "abs".into(),
            section: Section::Undef,
            offset: 0,
            size: 0,
            global: true,
            kind: SymKind::NoType,
        });
        let root = std::env::temp_dir().join(format!("urc-arm-call-range-{}", std::process::id()));
        std::fs::create_dir_all(&root).unwrap();
        let input = root.join("input.o");
        let output = root.join("run");
        std::fs::write(&input, crate::macho::write(&object, Arch::Aarch64)).unwrap();
        let linked = Command::new("cc")
            .arg(input)
            .arg("-o")
            .arg(&output)
            .output()
            .unwrap();
        assert!(
            linked.status.success(),
            "{}",
            String::from_utf8_lossy(&linked.stderr)
        );
        let result = Command::new(output).output().unwrap();
        assert!(
            result.status.success(),
            "{}: {}",
            result.status,
            String::from_utf8_lossy(&result.stderr)
        );
        std::fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn constants_of_logical_instructions() {
        // What the assembler makes of `and x0, x1, #...`.
        for (value, code) in [
            (0xffu64, 0x92401c20u32),
            (1, 0x92400020),
            (0xffff_ffff_ffff_fffe, 0x927ff820),
            (0x5555_5555_5555_5555, 0x9200f020),
            (0x3f3f_3f3f_3f3f_3f3f, 0x9200d420),
            (0x8000_0000_0000_0001, 0x92410420),
            (0x0f0f_0f0f_0f0f_0f0f, 0x9200cc20),
            (0xff00, 0x92781c20),
        ] {
            let bits = bitmask(value).unwrap();
            assert_eq!(0x92000000 | bits << 10 | 1 << 5, code, "{value:#x}");
        }
        // Those are all there are.
        let count = (0..1 << 16)
            .filter(|&value| bitmask(value).is_some())
            .count();
        assert_eq!(count, 16 * 17 / 2);
        assert!(bitmask(0).is_none() && bitmask(u64::MAX).is_none());
    }

    #[test]
    fn long_conditions_cover_forward_and_backward_targets() {
        let mut a = Asm::default();
        let start = a.new_label();
        let end = a.new_label();
        a.bind(start);
        a.jcc(Cond::Ne, end);
        a.code.resize(1_100_000, 0);
        a.jcc(Cond::E, start);
        a.bind(end);
        a.finish();
        let instruction = |at| u32::from_le_bytes(a.code[at..at + 4].try_into().unwrap());
        assert_eq!(instruction(0), 0x5400_0040); // inverse EQ skips B
        assert_eq!(instruction(1_100_004), 0x5400_0041); // inverse NE skips B
        let target =
            |at| at as i64 + ((((instruction(at) & 0x03ff_ffff) << 6) as i32 >> 6) as i64) * 4;
        assert_eq!(target(4), a.code.len() as i64);
        assert_eq!(target(1_100_008), 0);
    }
}

/// Keep direct calls inside a large object within BL's ±128 MiB reach.
/// Each callee gets one function-local veneer. The veneer loads its final
/// address through the usual page/GOT relocations and tail-jumps using IP0;
/// BL still sets LR to the original call site's return address.
pub(crate) fn extend_call_range(code: &mut Vec<u8>, relocs: &mut Vec<Reloc>) -> Result<(), String> {
    let original_len = code.len();
    if original_len % 4 != 0 {
        return Err("unaligned arm64 function".into());
    }
    let mut veneers = urc_span::FxHashMap::default();
    let mut rewritten = Vec::with_capacity(relocs.len());
    for relocation in std::mem::take(relocs) {
        if relocation.kind != RelocKind::ArmBranch26 {
            rewritten.push(relocation);
            continue;
        }
        let at = relocation.offset as usize;
        if relocation.addend != 0
            || at % 4 != 0
            || at.checked_add(4).is_none_or(|end| end > original_len)
        {
            return Err("invalid arm64 call relocation".into());
        }
        let instruction = u32::from_le_bytes(code[at..at + 4].try_into().unwrap());
        if instruction & 0xfc00_0000 != 0x9400_0000 {
            return Err("arm64 call relocation does not point to BL".into());
        }
        let veneer = *veneers.entry(relocation.symbol.clone()).or_insert_with(|| {
            let veneer = code.len();
            // adrp x16, symbol@GOTPAGE; ldr x16, [x16, symbol@GOTPAGEOFF]; br x16
            for instruction in [0x9000_0010u32, 0xf940_0210, 0xd61f_0200] {
                code.extend_from_slice(&instruction.to_le_bytes());
            }
            for (offset, kind) in [
                (veneer, RelocKind::ArmGotPage21),
                (veneer + 4, RelocKind::ArmGotPageOff12),
            ] {
                rewritten.push(Reloc {
                    offset: offset as u64,
                    symbol: relocation.symbol.clone(),
                    kind,
                    addend: 0,
                });
            }
            veneer
        });
        let delta = veneer as i64 - at as i64;
        if delta % 4 != 0 || !(-(1i64 << 27)..(1i64 << 27)).contains(&delta) {
            return Err("one arm64 function exceeds the call veneer range".into());
        }
        code[at..at + 4]
            .copy_from_slice(&(0x9400_0000u32 | ((delta >> 2) as u32 & 0x03ff_ffff)).to_le_bytes());
    }
    *relocs = rewritten;
    Ok(())
}

pub(crate) fn reg(r: Reg) -> u32 {
    match r {
        Reg::Rax => 0,
        Reg::Rdx => 1,
        Reg::Rdi => 2,
        Reg::Rsi => 3,
        Reg::R8 => 4,
        Reg::R9 => 5,
        Reg::R10 => 6,
        Reg::R11 => 7,
        Reg::R12 => 8,
        Reg::Rcx => 9,
        Reg::Rbx => 10,
        Reg::R13 => 11,
        Reg::R14 => 12,
        Reg::R15 => 13,
        Reg::T0 => 14,
        Reg::T1 => 15,
        Reg::Rbp => 29,
        Reg::Rsp => 31,
        Reg::S0 => 19,
        Reg::S1 => 20,
        Reg::S2 => 21,
        Reg::S3 => 22,
        Reg::S4 => 23,
        Reg::S5 => 24,
        Reg::S6 => 25,
        Reg::S7 => 26,
        Reg::S8 => 27,
        Reg::S9 => 28,
    }
}

#[derive(Clone, Copy, Debug)]
pub enum BinaryFloat {
    Add,
    Mul,
    Sub,
    Div,
}

#[derive(Clone, Copy, Default)]
enum Flags {
    #[default]
    Add,
    Sub,
    Float,
    Mul,
}

#[derive(Default)]
pub struct Asm {
    pub code: Vec<u8>,
    pub relocs: Vec<Reloc>,
    labels: Vec<Option<usize>>,
    fixups: Vec<(usize, Label, bool)>,
    flags: Flags,
    /// The accesses that had to compute their address from the frame pointer.
    far: Vec<Far>,
    /// How many registers are on the stack: it's not at the end of the frame then.
    pushed: i32,
}

/// An access of the frame that is too far from the frame pointer for one instruction.
struct Far {
    /// Where its address is computed, and the access that follows.
    at: usize,
    access: usize,
    disp: i32,
    size: u32,
}

/// How instructions name a constant that repeats a run of ones: N, immr and imms.
fn bitmask(value: u64) -> Option<u32> {
    if value == 0 || value == u64::MAX {
        return None;
    }
    let mut size = 64;
    while size > 2 {
        let half = size / 2;
        let mask = (1 << half) - 1;
        if value & mask != value >> half & mask {
            break;
        }
        size = half;
    }
    let mask = u64::MAX >> (64 - size);
    let part = value & mask;
    let ones = part.count_ones();
    // Rotated so that the run starts at the lowest bit.
    let run = u64::MAX >> (64 - ones);
    let rotate = |by: u32| (part >> by | part << (size - by) % 64) & mask;
    let start = (0..size).find(|&by| (if by == 0 { part } else { rotate(by) }) == run)?;
    let immr = (size - start) % size;
    let imms = !(2 * size - 1) & 0x3f | (ones - 1);
    Some(u32::from(size == 64) << 12 | immr << 6 | imms)
}

/// How `fmov` spells a float: three bits of exponent, and four after the point.
fn float_imm(double: bool, bits: u64) -> Option<u32> {
    // As an `f64`, which has more bits of both.
    let bits = if double {
        bits
    } else {
        f64::from(f32::from_bits(bits as u32)).to_bits()
    };
    let exponent = bits >> 54 & 0x1ff;
    let fits = bits & (u64::MAX >> 16) == 0 && matches!(exponent, 0x100 | 0x0ff);
    fits.then_some((bits >> 56 & 0x80 | bits >> 48 & 0x7f) as u32)
}

impl Asm {
    pub fn crc32(&mut self, dst: Reg, accumulator: Reg, data: Reg, bytes: u64, castagnoli: bool) {
        debug_assert!(matches!(bytes, 1 | 2 | 4 | 8));
        let opcode = if castagnoli { 0x1ac05000 } else { 0x1ac04000 };
        self.emit(
            opcode
                | (bytes.trailing_zeros() << 10)
                | if bytes == 8 { 1 << 31 } else { 0 }
                | (reg(data) << 16)
                | (reg(accumulator) << 5)
                | reg(dst),
        );
    }
    pub fn reverse_bits(&mut self, dst: Reg, src: Reg) {
        self.emit(0xdac00000 | (reg(src) << 5) | reg(dst)); // RBIT dst, src
    }
    pub fn swap_bytes(&mut self, dst: Reg, src: Reg) {
        self.emit(0xdac00c00 | (reg(src) << 5) | reg(dst)); // REV dst, src
    }
    /// Loads or stores a register by number, zero-extending what is loaded.
    pub fn transfer(&mut self, register: u32, vector: bool, at: Mem, size: u64, load: bool) {
        let (width, opcode) = match (vector, size) {
            (true, 9..) => (16, if load { 0x3dc00000 } else { 0x3d800000 }),
            (true, _) => (8, if load { 0xfd400000 } else { 0xfd000000 }),
            _ => (8, if load { 0xf9400000 } else { 0xf9000000 }),
        };
        let encoded = self.memory(opcode, width, at);
        self.emit(encoded | register);
    }

    pub fn simd_shift(
        &mut self,
        dst: Mem,
        left: Mem,
        right: Mem,
        bytes: u64,
        lane: u64,
        op: Shift,
    ) -> bool {
        if !(bytes.is_multiple_of(16) || (bytes == 8 && lane < 8)) {
            return false;
        }
        let wide = bytes >= 16;
        let chunk = if wide { 16 } else { 8 };
        let q = if wide { 1 << 30 } else { 0 };
        let size = lane.trailing_zeros() << 22;
        // v30/v31 are caller-saved scratch registers. Shift counts satisfy
        // the intrinsic's contract, so negating them gives NEON right shifts.
        for offset in (0..bytes as i32).step_by(chunk as usize) {
            let at = |m: Mem| Mem {
                disp: m.disp + offset,
                ..m
            };
            let load = if wide { 0x3dc00000 } else { 0xfd400000 };
            let instruction = self.memory(load, chunk, at(left));
            self.emit(instruction | 30);
            let instruction = self.memory(load, chunk, at(right));
            self.emit(instruction | 31);
            if !matches!(op, Shift::Shl) {
                self.emit(0x2e20b800 | q | size | (31 << 5) | 31); // NEG counts
            }
            let unsigned = if matches!(op, Shift::Sar) { 0 } else { 1 << 29 };
            self.emit(0x0e204400 | q | size | unsigned | (31 << 16) | (30 << 5) | 30);
            let store = if wide { 0x3d800000 } else { 0xfd000000 };
            let instruction = self.memory(store, chunk, at(dst));
            self.emit(instruction | 30);
        }
        true
    }
    /// Applies an instruction on three vectors of the same shape, which `opcode` is without its
    /// width. `invert`: and turns all bits of the result around.
    pub fn simd_lanes(
        &mut self,
        (dst, left, right): (Mem, Mem, Mem),
        bytes: u64,
        opcode: u32,
        invert: bool,
    ) {
        let (chunk, q) = if bytes >= 16 { (16, 1 << 30) } else { (8, 0) };
        for offset in (0..bytes as i32).step_by(chunk as usize) {
            let at = |m: Mem| Mem {
                disp: m.disp + offset,
                ..m
            };
            let load = if chunk == 16 { 0x3dc00000 } else { 0xfd400000 };
            let instruction = self.memory(load, chunk, at(left));
            self.emit(instruction | 30);
            let instruction = self.memory(load, chunk, at(right));
            self.emit(instruction | 31);
            self.emit(opcode | q | (31 << 16) | (30 << 5) | 30);
            if invert {
                self.emit(0x2e205800 | q | (30 << 5) | 30); // NOT
            }
            let store = if chunk == 16 { 0x3d800000 } else { 0xfd000000 };
            let instruction = self.memory(store, chunk, at(dst));
            self.emit(instruction | 30);
        }
    }
    /// Fills `bytes` with the lowest lane of `src`.
    pub fn simd_splat(&mut self, dst: Mem, src: Reg, bytes: u64, lane: u64) {
        let (chunk, q) = if bytes >= 16 { (16, 1 << 30) } else { (8, 0) };
        self.emit(0x0e000c00 | q | ((lane as u32) << 16) | (reg(src) << 5) | 30); // DUP
        for offset in (0..bytes as i32).step_by(chunk as usize) {
            let to = Mem {
                disp: dst.disp + offset,
                ..dst
            };
            let store = if chunk == 16 { 0x3d800000 } else { 0xfd000000 };
            let instruction = self.memory(store, chunk, to);
            self.emit(instruction | 30);
        }
    }
    /// The smallest or largest lane of 16 bytes, by the instruction `opcode`.
    pub fn simd_across(&mut self, dst: Reg, src: Mem, opcode: u32) {
        let instruction = self.memory(0x3dc00000, 16, src);
        self.emit(instruction | 30);
        self.emit(opcode | (1 << 30) | (30 << 5) | 30);
        self.emit(0x1e260000 | (30 << 5) | reg(dst)); // FMOV w, s30
    }
    pub fn leading_zeros(&mut self, dst: Reg, src: Reg) {
        self.emit(0xdac01000 | (reg(src) << 5) | reg(dst)); // CLZ dst, src
    }
    pub fn trailing_zeros(&mut self, dst: Reg, src: Reg) {
        self.emit(0xdac00000 | (reg(src) << 5) | 16); // RBIT x16, src
        self.emit(0xdac01000 | (16 << 5) | reg(dst)); // CLZ dst, x16
    }
    pub(crate) fn emit(&mut self, word: u32) {
        self.code.extend_from_slice(&word.to_le_bytes());
    }
    fn patch(&mut self, at: usize, word: u32) {
        self.code[at..at + 4].copy_from_slice(&word.to_le_bytes());
    }
    fn imm(&mut self, dst: u32, imm: u64) {
        let mut zeros = 0;
        let mut ones = 0;
        for index in 0_u32..4_u32 {
            let half = (imm >> (index * 16)) & 0xffff_u64;
            if half == 0 {
                zeros += 1;
            }
            if half == 0xffff {
                ones += 1;
            }
        }
        let invert = ones > zeros;
        self.emit(
            if invert { 0x92800000 } else { 0xd2800000 }
                | (((if invert { !imm } else { imm }) as u32 & 0xffff) << 5)
                | dst,
        );
        for shift in 1..4 {
            let half = (imm >> (shift * 16)) as u32 & 0xffff;
            if half != if invert { 0xffff } else { 0 } {
                self.emit(0xf2800000 | (shift << 21) | (half << 5) | dst);
            }
        }
    }
    fn imm_fixed(&mut self, dst: u32, imm: u64) {
        self.emit(0xd2800000 | ((imm as u32 & 0xffff) << 5) | dst);
        for shift in 1..4 {
            self.emit(
                0xf2800000 | (shift << 21) | (((imm >> (shift * 16)) as u32 & 0xffff) << 5) | dst,
            );
        }
    }
    fn mov(&mut self, dst: u32, src: u32) {
        self.emit(0xaa0003e0 | (src << 16) | dst);
    }
    fn address(&mut self, m: Mem) -> u32 {
        if m.disp == 0 {
            return reg(m.base);
        }
        self.address_into(16, m);
        16
    }
    fn address_into(&mut self, dst: u32, m: Mem) {
        if m.disp == 0 {
            if dst == reg(m.base) {
                return;
            }
            if m.base == Reg::Rsp || dst == 31 {
                self.emit(0x91000000 | (reg(m.base) << 5) | dst);
            } else {
                self.mov(dst, reg(m.base));
            }
            return;
        }
        let distance = m.disp.unsigned_abs();
        let immediate = if distance <= 4095 {
            Some((distance, 0))
        } else if distance % 4096 == 0 && distance / 4096 <= 4095 {
            Some((distance / 4096, 1 << 22))
        } else {
            None
        };
        if let Some((immediate, shift)) = immediate {
            let opcode = if m.disp < 0 { 0xd1000000 } else { 0x91000000 };
            self.emit(opcode | shift | (immediate << 10) | (reg(m.base) << 5) | dst);
            return;
        }
        self.imm(17, m.disp as i64 as u64);
        // ADD extended-register accepts SP as the base.
        self.emit(0x8b206000 | (17 << 16) | (reg(m.base) << 5) | dst);
    }
    /// Room for the frame's size comes last.
    pub fn prologue(&mut self) -> usize {
        self.emit(0xa9bf7bfd); // stp fp, lr, [sp, #-16]!
        self.emit(0x910003fd); // mov fp, sp
        let at = self.code.len();
        self.emit(0x5100_0000);
        self.emit(0x5100_0000);
        at
    }
    pub fn patch_frame(&mut self, at: usize, frame: i32) {
        let (high, low) = (frame as u32 >> 12, frame as u32 & 0xfff);
        const NOP: u32 = 0xd503_201f;
        let sub = |imm: u32, shifted: u32| match imm {
            0 => NOP,
            _ => 0xd100_03ff | (shifted << 22) | (imm << 10),
        };
        self.patch(at, sub(low, 0));
        self.patch(at + 4, sub(high, 1));
    }
    /// Makes the frame at the end of the function instead: a page at a time, so that a stack
    /// overflow hits the guard page.
    pub fn probe_frame(&mut self, at: usize, frame: i32) {
        let branch = |from: usize, to: usize| {
            let words = (to as i64 - from as i64) / 4;
            0x1400_0000 | (words as u32 & 0x03ff_ffff)
        };
        let start = self.code.len();
        self.patch(at, branch(at, start));
        self.imm_fixed(16, frame as u64);
        self.emit(0xcb3063f0); // sub x16, sp, x16
        self.emit(0xd14007ff); // sub sp, sp, #4096
        self.emit(0xf90003ff); // str xzr, [sp]
        self.emit(0xeb3063ff); // cmp sp, x16
        self.emit(0x54000008 | ((-3i32 as u32 & 0x7ffff) << 5)); // b.hi
        self.emit(0x9100021f); // mov sp, x16
        let end = self.code.len();
        self.emit(branch(end, at + 8));
    }
    /// Saves pairs of the registers that calls preserve: from `[fp]` down, as compact unwind
    /// info has them.
    pub fn save_registers(&mut self, pairs: usize, float_pairs: usize) {
        self.saved_registers(pairs, float_pairs, 0);
    }
    pub fn restore_registers(&mut self, pairs: usize, float_pairs: usize) {
        self.saved_registers(pairs, float_pairs, 1 << 22);
    }
    fn saved_registers(&mut self, pairs: usize, float_pairs: usize, load: u32) {
        let ints = (0..pairs as u32).map(|i| (0xa900_0000, 19 + 2 * i));
        let floats = (0..float_pairs as u32).map(|i| (0x6d00_0000, 8 + 2 * i));
        for (i, (opcode, first)) in ints.chain(floats).enumerate() {
            // The first of the pair is at the higher address.
            let offset = (-2 * (i as i32 + 1)) as u32 & 0x7f;
            self.emit(opcode | load | (offset << 15) | (first << 10) | (29 << 5) | (first + 1));
        }
    }

    // Forms with a destination of their own.

    /// Add, subtract and compare set the flags.
    pub fn op3(&mut self, op: Alu, wide: bool, dst: Reg, a: Reg, b: Reg) {
        let sf = u32::from(wide) << 31;
        let (code, dst) = match op {
            Alu::Add => (0x2b000000, reg(dst)),
            Alu::Sub => (0x6b000000, reg(dst)),
            Alu::Cmp => (0x6b000000, 31),
            Alu::And => (0x0a000000, reg(dst)),
            Alu::Or => (0x2a000000, reg(dst)),
            Alu::Xor => (0x4a000000, reg(dst)),
            Alu::Adc | Alu::Sbb => unreachable!("two operands"),
        };
        self.emit(sf | code | (reg(b) << 16) | (reg(a) << 5) | dst);
        self.flags = if op == Alu::Add {
            Flags::Add
        } else {
            Flags::Sub
        };
    }
    /// The same with a constant below 4096, for add, subtract and compare.
    pub fn op3_imm(&mut self, op: Alu, wide: bool, dst: Reg, a: Reg, imm: u32) {
        let sf = u32::from(wide) << 31;
        let (code, dst) = match op {
            Alu::Add => (0x31000000, reg(dst)),
            Alu::Sub => (0x71000000, reg(dst)),
            Alu::Cmp => (0x71000000, 31),
            _ => unreachable!("no such immediate form"),
        };
        debug_assert!(imm < 4096);
        self.emit(sf | code | (imm << 10) | (reg(a) << 5) | dst);
        self.flags = if op == Alu::Add {
            Flags::Add
        } else {
            Flags::Sub
        };
    }
    /// `dst = a + (b << shift)`
    pub fn add_shifted(&mut self, dst: Reg, a: Reg, b: Reg, shift: u32) {
        self.emit(0x8b000000 | (reg(b) << 16) | (shift << 10) | (reg(a) << 5) | reg(dst));
    }
    pub fn mul3(&mut self, dst: Reg, a: Reg, b: Reg) {
        self.emit(0x9b007c00 | (reg(b) << 16) | (reg(a) << 5) | reg(dst));
    }
    /// `dst = a * b` for 64 bits. The operands and `dst` can be the same. `NE` if it overflowed.
    pub fn mul_checked(&mut self, signed: bool, dst: Reg, a: Reg, b: Reg) {
        let high = if signed { 0x9b407c00 } else { 0x9bc07c00 };
        self.emit(high | (reg(b) << 16) | (reg(a) << 5) | 16);
        self.mul3(dst, a, b);
        if signed {
            // cmp x16, dst, asr #63
            self.emit(0xeb80fc1f | (reg(dst) << 16) | (16 << 5));
        } else {
            self.emit(0xf100001f | (16 << 5));
        }
        self.flags = Flags::Sub;
    }
    pub fn div3(&mut self, signed: bool, remainder: bool, dst: Reg, a: Reg, b: Reg) {
        let code = if signed { 0x9ac00c00 } else { 0x9ac00800 };
        self.emit(code | (reg(b) << 16) | (reg(a) << 5) | 16);
        if remainder {
            // msub dst, x16, b, a
            self.emit(0x9b008000 | (reg(b) << 16) | (reg(a) << 10) | (16 << 5) | reg(dst));
        } else {
            self.mov(reg(dst), 16);
        }
    }
    /// The count is taken modulo the width.
    pub fn shift3(&mut self, op: Shift, wide: bool, dst: Reg, a: Reg, count: Reg) {
        let op = match op {
            Shift::Shl => 0,
            Shift::Shr => 1,
            Shift::Sar => 2,
        };
        let sf = u32::from(wide) << 31;
        self.emit(sf | 0x1ac02000 | (op << 10) | (reg(count) << 16) | (reg(a) << 5) | reg(dst));
    }
    pub fn shift3_imm(&mut self, op: Shift, wide: bool, dst: Reg, a: Reg, imm: u32) {
        let bits = if wide { 64 } else { 32 };
        let imm = imm % bits;
        let (rotate, end) = if op == Shift::Shl {
            ((bits - imm) % bits, bits - imm - 1)
        } else {
            (imm, bits - 1)
        };
        let code = match (wide, op == Shift::Sar) {
            (true, true) => 0x93400000,
            (true, false) => 0xd3400000,
            (false, true) => 0x13000000,
            (false, false) => 0x53000000,
        };
        self.emit(code | (rotate << 16) | (end << 10) | (reg(a) << 5) | reg(dst));
    }
    pub fn fp3(&mut self, op: BinaryFloat, double: bool, dst: Xmm, a: Xmm, b: Xmm) {
        let code = match op {
            BinaryFloat::Add => 0x1e202800,
            BinaryFloat::Mul => 0x1e200800,
            BinaryFloat::Sub => 0x1e203800,
            BinaryFloat::Div => 0x1e201800,
        };
        self.emit(
            code | (u32::from(double) << 22)
                | ((b.0 as u32) << 16)
                | ((a.0 as u32) << 5)
                | dst.0 as u32,
        );
    }
    /// And, or, exclusive or with a constant. `false` if there is no such instruction.
    pub fn logical_imm(&mut self, op: Alu, dst: Reg, a: Reg, imm: u64) -> bool {
        let code = match op {
            Alu::And => 0x92000000,
            Alu::Or => 0xb2000000,
            Alu::Xor => 0xd2000000,
            _ => return false,
        };
        let Some(bits) = bitmask(imm) else {
            return false;
        };
        self.emit(code | (bits << 10) | (reg(a) << 5) | reg(dst));
        true
    }
    /// `dst = a` rotated right.
    pub fn rotate(&mut self, wide: bool, dst: Reg, a: Reg, count: Reg) {
        let sf = u32::from(wide) << 31;
        self.emit(sf | 0x1ac02c00 | (reg(count) << 16) | (reg(a) << 5) | reg(dst));
    }
    pub fn rotate_imm(&mut self, wide: bool, dst: Reg, a: Reg, imm: u32) {
        let code = if wide { 0x93c00000 } else { 0x13800000 };
        self.emit(code | (reg(a) << 16) | (imm << 10) | (reg(a) << 5) | reg(dst));
    }
    /// An operation on one register: `opcode` is that for 32 bits.
    pub fn unary(&mut self, opcode: u32, wide: bool, dst: Reg, a: Reg) {
        self.emit(opcode | (u32::from(wide) << 31) | (reg(a) << 5) | reg(dst));
    }
    /// The lowest `bits` of a register.
    pub fn low_bits(&mut self, dst: Reg, a: Reg, bits: u32) {
        debug_assert!((1..64).contains(&bits));
        self.emit(0xd3400000 | ((bits - 1) << 10) | (reg(a) << 5) | reg(dst));
    }
    /// `dst = if c { yes } else { no }`
    pub fn select(&mut self, c: Cond, dst: Reg, yes: Reg, no: Reg) {
        self.emit(
            0x9a800000 | (reg(no) << 16) | (self.condition(c) << 12) | (reg(yes) << 5) | reg(dst),
        );
    }
    pub fn select_float(&mut self, c: Cond, double: bool, dst: Xmm, yes: Xmm, no: Xmm) {
        self.emit(
            0x1e200c00
                | (u32::from(double) << 22)
                | ((no.0 as u32) << 16)
                | (self.condition(c) << 12)
                | ((yes.0 as u32) << 5)
                | dst.0 as u32,
        );
    }
    /// `dst = if c { a } else { all ones, or zero }`
    pub fn select_or_fill(&mut self, c: Cond, wide: bool, dst: Reg, a: Reg, ones: bool) {
        let code = if ones { 0x5a800000 } else { 0x1a800000 };
        let sf = u32::from(wide) << 31;
        self.emit(sf | code | (31 << 16) | (self.condition(c) << 12) | (reg(a) << 5) | reg(dst));
    }
    /// `dst = a * factor + base`
    pub fn scaled(&mut self, dst: Reg, a: Reg, factor: u64, base: Reg) {
        self.imm(17, factor);
        self.emit(0x9b000000 | (17 << 16) | (reg(base) << 10) | (reg(a) << 5) | reg(dst));
    }
    /// A constant that fits in one instruction, or `false`.
    pub fn float_imm(&mut self, double: bool, dst: Xmm, bits: u64) -> bool {
        if bits == 0 {
            self.emit(if double { 0x9e6703e0 } else { 0x1e2703e0 } | dst.0 as u32);
            return true;
        }
        let Some(imm) = float_imm(double, bits) else {
            return false;
        };
        self.emit(0x1e201000 | (u32::from(double) << 22) | (imm << 13) | dst.0 as u32);
        true
    }
    /// Rounds to the nearest.
    pub fn int_to_float(&mut self, double: bool, signed: bool, dst: Xmm, src: Reg) {
        let opcode = if signed { 0x9e220000 } else { 0x9e230000 };
        self.emit(opcode | (u32::from(double) << 22) | (reg(src) << 5) | dst.0 as u32);
    }
    /// Saturates, and makes zero of what isn't a number.
    pub fn float_to_int(&mut self, double: bool, signed: bool, wide: bool, dst: Reg, src: Xmm) {
        let opcode = if signed { 0x1e380000 } else { 0x1e390000 };
        let sizes = (u32::from(wide) << 31) | (u32::from(double) << 22);
        self.emit(opcode | sizes | ((src.0 as u32) << 5) | reg(dst));
    }
    /// An operation on one float: `opcode` is that for `f32`.
    pub fn fp1(&mut self, opcode: u32, double: bool, dst: Xmm, a: Xmm) {
        self.emit(opcode | (u32::from(double) << 22) | ((a.0 as u32) << 5) | dst.0 as u32);
    }
    /// `dst = a * b + c`, rounded once.
    pub fn fma(&mut self, double: bool, dst: Xmm, [a, b, c]: [Xmm; 3]) {
        self.emit(
            0x1f000000
                | (u32::from(double) << 22)
                | ((b.0 as u32) << 16)
                | ((c.0 as u32) << 10)
                | ((a.0 as u32) << 5)
                | dst.0 as u32,
        );
    }
    pub fn mov_f(&mut self, double: bool, dst: Xmm, src: Xmm) {
        self.emit(0x1e204000 | (u32::from(double) << 22) | ((src.0 as u32) << 5) | dst.0 as u32);
    }
    pub fn epilogue(&mut self) {
        self.emit(0x910003bf); // mov sp, fp
        self.emit(0xa8c17bfd); // ldp fp, lr, [sp], #16
        self.emit(0xd65f03c0);
    }
    pub fn new_label(&mut self) -> Label {
        let label = Label(self.labels.len() as u32);
        self.labels.push(None);
        label
    }
    pub fn bind(&mut self, l: Label) {
        self.labels[l.0 as usize] = Some(self.code.len());
    }
    pub fn offset(&self, l: Label) -> u32 {
        self.labels[l.0 as usize].expect("bound label") as u32
    }
    pub fn finish(&mut self) {
        let expanded = self.fixups.iter().any(|&(at, label, conditional)| {
            conditional
                && self.labels[label.0 as usize].is_some_and(|target| {
                    !(-262144..262144).contains(&((target as i64 - at as i64) / 4))
                })
        });
        if expanded {
            // Reserve a second instruction for each conditional in this large
            // function. This single expansion pass cannot push another short
            // branch out of reach without also giving it a long-form slot.
            let conditional: Vec<_> = self
                .fixups
                .iter()
                .filter_map(|&(at, _, c)| c.then_some(at))
                .collect();
            let position = |old: usize| old + 4 * conditional.partition_point(|&at| at < old);
            let old = std::mem::take(&mut self.code);
            self.code.reserve(old.len() + 4 * conditional.len());
            let mut next = 0;
            for (index, word) in old.chunks_exact(4).enumerate() {
                let at = index * 4;
                self.code.extend_from_slice(word);
                if conditional.get(next) == Some(&at) {
                    self.emit(0xd503201f); // spare NOP, replaced for a long branch
                    next += 1;
                }
            }
            for label in self.labels.iter_mut().flatten() {
                *label = position(*label);
            }
            for (at, _, _) in &mut self.fixups {
                *at = position(*at);
            }
            for relocation in &mut self.relocs {
                relocation.offset = position(relocation.offset as usize) as u64;
            }
        }
        for (at, label, conditional) in std::mem::take(&mut self.fixups) {
            let target = self.labels[label.0 as usize].expect("bound branch target");
            let delta = (target as i64 - at as i64) / 4;
            let old = u32::from_le_bytes(self.code[at..at + 4].try_into().unwrap());
            let word = if conditional {
                if !(-262144..262144).contains(&delta) {
                    assert!(expanded, "long conditional has a reserved slot");
                    let long = (target as i64 - at as i64 - 4) / 4;
                    assert!(
                        (-33554432..33554432).contains(&long),
                        "ARM long branch out of range"
                    );
                    self.patch(at + 4, 0x14000000 | (long as u32 & 0x3ffffff));
                    0x54000000 | ((old & 15) ^ 1) | (2 << 5)
                } else {
                    old | ((delta as u32 & 0x7ffff) << 5)
                }
            } else {
                assert!(
                    (-33554432..33554432).contains(&delta),
                    "ARM branch out of range"
                );
                old | (delta as u32 & 0x3ffffff)
            };
            self.patch(at, word);
        }
    }
    pub fn mov_rr(&mut self, s: Size, dst: Reg, src: Reg) {
        if dst == Reg::Rsp || src == Reg::Rsp {
            self.emit(0x91000000 | (reg(src) << 5) | reg(dst));
        } else if s == Size::B64 {
            self.mov(reg(dst), reg(src));
        } else {
            self.zx_rr(s, dst, src);
        }
    }
    pub fn mov_ri(&mut self, dst: Reg, imm: u64) {
        self.imm(reg(dst), imm);
    }
    fn memory(&mut self, opcode: u32, size: u64, m: Mem) -> u32 {
        if m.disp >= 0 && m.disp as u64 % size == 0 && (m.disp as u64 / size) < 4096 {
            opcode | ((m.disp as u32 / size as u32) << 10) | (reg(m.base) << 5)
        } else if (-256..256).contains(&m.disp) {
            (opcode & !0x01000000) | ((m.disp as u32 & 0x1ff) << 12) | (reg(m.base) << 5)
        } else {
            let at = self.code.len();
            let base = self.address(m);
            if m.base == Reg::Rbp && self.pushed == 0 {
                self.far.push(Far {
                    at,
                    access: self.code.len(),
                    disp: m.disp,
                    size: size as u32,
                });
            }
            opcode | (base << 5)
        }
    }
    /// Has what's far from the frame pointer be accessed from the stack pointer, `frame` bytes
    /// below, where that takes fewer instructions. Comes before `finish`.
    pub fn shorten(&mut self, frame: i32) {
        let mut far = std::mem::take(&mut self.far);
        far.retain(|far| {
            let offset = (frame + far.disp) as u32;
            far.disp < 0 && offset.is_multiple_of(far.size) && offset / far.size < 4096
        });
        if far.is_empty() {
            return;
        }
        // How much is gone after each.
        let mut gone = Vec::with_capacity(far.len());
        let (mut to, mut from) = (far[0].at, far[0].at);
        for far in &far {
            self.code.copy_within(from..far.at, to);
            to += far.at - from;
            let word = self.code[far.access..far.access + 4].try_into().unwrap();
            let offset = (frame + far.disp) as u32 / far.size;
            let access = u32::from_le_bytes(word) & !(31 << 5) | (31 << 5) | (offset << 10);
            self.patch(to, access);
            to += 4;
            from = far.access + 4;
            gone.push(from - to);
        }
        let end = self.code.len();
        self.code.copy_within(from..end, to);
        self.code.truncate(to + end - from);
        let moved = |old: usize| match far.partition_point(|far| far.at < old) {
            0 => old,
            before => old - gone[before - 1],
        };
        for label in self.labels.iter_mut().flatten() {
            *label = moved(*label);
        }
        for (at, _, _) in &mut self.fixups {
            *at = moved(*at);
        }
        for relocation in &mut self.relocs {
            relocation.offset = moved(relocation.offset as usize) as u64;
        }
    }
    pub fn load(&mut self, s: Size, dst: Reg, m: Mem) {
        let op = match s {
            Size::B8 => 0x39400000,
            Size::B16 => 0x79400000,
            Size::B32 => 0xb9400000,
            Size::B64 => 0xf9400000,
        };
        let op = self.memory(op, s.bytes(), m);
        self.emit(op | reg(dst));
    }
    pub fn atomic_load(&mut self, s: Size, dst: Reg, ptr: Reg) {
        // LDAR supplies acquire ordering, which also satisfies relaxed loads.
        let opcode = match s {
            Size::B8 => 0x08dffc00,
            Size::B16 => 0x48dffc00,
            Size::B32 => 0x88dffc00,
            Size::B64 => 0xc8dffc00,
        };
        self.emit(opcode | (reg(ptr) << 5) | reg(dst));
    }

    pub fn atomic_store(&mut self, s: Size, ptr: Reg, value: Reg) {
        let opcode = match s {
            Size::B8 => 0x089ffc00,
            Size::B16 => 0x489ffc00,
            Size::B32 => 0x889ffc00,
            Size::B64 => 0xc89ffc00,
        };
        self.emit(opcode | (reg(ptr) << 5) | reg(value)); // STLR
    }

    pub fn atomic_fence(&mut self) {
        self.emit(0xd5033bbf); // DMB ISH
    }

    pub fn barrier(&mut self, opcode: u32, domain: u8) {
        self.emit(opcode | ((domain as u32) << 8));
    }

    pub fn copy_128(&mut self, dst: Mem, src: Mem) {
        let near = |m: Mem| m.disp % 8 == 0 && (-512..512).contains(&m.disp);
        if !near(dst) || !near(src) {
            // Addresses need x16 and x17. Nothing else uses v28.
            self.transfer(28, true, src, 16, true);
            self.transfer(28, true, dst, 16, false);
            return;
        }
        for (opcode, m) in [(0xa9400000, src), (0xa9000000, dst)] {
            let address = (((m.disp / 8) as u32 & 0x7f) << 15) | (reg(m.base) << 5);
            self.emit(opcode | address | (17 << 10) | 16); // LDP/STP x16,x17
        }
    }

    /// Expected value in Rax; returns the observed value in Rax and a boolean.
    /// LDAXR/STLXR provide acquire/release ordering, including SeqCst RMWs.
    pub fn atomic_cmpxchg(&mut self, s: Size, ptr: Reg, value: Reg, success: Reg) {
        self.zx_rr(s, Reg::Rax, Reg::Rax);
        self.mov(16, reg(Reg::Rax));
        let retry = self.new_label();
        let mismatch = self.new_label();
        let done = self.new_label();
        self.bind(retry);
        let load = match s {
            Size::B8 => 0x085ffc00,
            Size::B16 => 0x485ffc00,
            Size::B32 => 0x885ffc00,
            Size::B64 => 0xc85ffc00,
        };
        self.emit(load | (reg(ptr) << 5) | reg(Reg::Rax));
        self.alu(Alu::Cmp, s == Size::B64, reg(Reg::Rax), 16);
        self.jcc(Cond::Ne, mismatch);
        let store = match s {
            Size::B8 => 0x0800fc00,
            Size::B16 => 0x4800fc00,
            Size::B32 => 0x8800fc00,
            Size::B64 => 0xc800fc00,
        };
        self.emit(store | (17 << 16) | (reg(ptr) << 5) | reg(value));
        self.alu(Alu::Cmp, false, 17, 31);
        self.jcc(Cond::Ne, retry);
        self.imm(reg(success), 1);
        self.jmp(done);
        self.bind(mismatch);
        self.emit(0xd5033f5f); // CLREX: discard the failed comparison's reservation.
        self.imm(reg(success), 0);
        self.bind(done);
    }
    pub fn store(&mut self, s: Size, m: Mem, src: Reg) {
        let op = match s {
            Size::B8 => 0x39000000,
            Size::B16 => 0x79000000,
            Size::B32 => 0xb9000000,
            Size::B64 => 0xf9000000,
        };
        let op = self.memory(op, s.bytes(), m);
        self.emit(op | reg(src));
    }
    pub fn store_imm(&mut self, s: Size, m: Mem, imm: i32) {
        let op = match s {
            Size::B8 => 0x39000000,
            Size::B16 => 0x79000000,
            Size::B32 => 0xb9000000,
            Size::B64 => 0xf9000000,
        };
        if imm == 0 {
            let op = self.memory(op, s.bytes(), m);
            self.emit(op | 31); // XZR
            return;
        }
        let distance = m.disp.unsigned_abs();
        if distance <= 4095 || distance.is_multiple_of(4096) && distance / 4096 <= 4095 {
            // An address takes only x16.
            self.imm(17, imm as i64 as u64);
            let op = self.memory(op, s.bytes(), m);
            self.emit(op | 17);
        } else {
            self.address_into(16, m);
            self.imm(17, imm as i64 as u64);
            self.emit(op | (16 << 5) | 17);
        }
    }
    pub fn load_zx(&mut self, from: Size, dst: Reg, m: Mem) {
        self.load(from, dst, m);
    }
    pub fn load_sx(&mut self, from: Size, dst: Reg, m: Mem) {
        if from == Size::B64 {
            self.load(from, dst, m);
            return;
        }
        let op = match from {
            Size::B8 => 0x39800000,
            Size::B16 => 0x79800000,
            _ => 0xb9800000,
        };
        let op = self.memory(op, from.bytes(), m);
        self.emit(op | reg(dst));
    }
    pub fn zx_rr(&mut self, from: Size, dst: Reg, src: Reg) {
        if from == Size::B64 {
            self.mov(reg(dst), reg(src));
        } else {
            self.emit(
                0xd3400000 | (((from.bytes() * 8 - 1) as u32) << 10) | (reg(src) << 5) | reg(dst),
            );
        }
    }
    pub fn sx_rr(&mut self, from: Size, dst: Reg, src: Reg) {
        if from == Size::B64 {
            self.mov(reg(dst), reg(src));
        } else {
            self.emit(
                0x93400000 | (((from.bytes() * 8 - 1) as u32) << 10) | (reg(src) << 5) | reg(dst),
            );
        }
    }
    pub fn lea(&mut self, dst: Reg, m: Mem) {
        self.address_into(reg(dst), m);
    }
    pub fn lea_rip(&mut self, dst: Reg, symbol: impl Into<Name>, addend: i64) {
        let symbol = symbol.into();
        let at = self.code.len() as u64;
        self.emit(0x90000000 | reg(dst));
        self.emit(0xf9400000 | (reg(dst) << 5) | reg(dst));
        self.relocs.push(Reloc {
            offset: at,
            symbol,
            kind: RelocKind::ArmGotPage21,
            addend: 0,
        });
        self.relocs.push(Reloc {
            offset: at + 4,
            symbol,
            kind: RelocKind::ArmGotPageOff12,
            addend: 0,
        });
        if addend != 0 {
            self.imm(17, addend as u64);
            self.emit(0x8b000000 | (17 << 16) | (reg(dst) << 5) | reg(dst));
        }
    }
    /// `x0` = the address of a thread-local. Keeps all other registers but the linker's.
    pub fn thread_local(&mut self, symbol: impl Into<Name>) {
        let symbol = symbol.into();
        for (offset, kind) in [
            (0, RelocKind::ArmThreadPage21),
            (4, RelocKind::ArmThreadPageOff12),
        ] {
            self.relocs.push(Reloc {
                offset: self.code.len() as u64 + offset,
                symbol,
                kind,
                addend: 0,
            });
        }
        self.emit(0x90000000); // adrp x0, descriptor
        self.emit(0xf9400000); // ldr x0, [x0, descriptor]
        self.emit(0xf9400010); // ldr x16, [x0]
        self.emit(0xd63f0200); // blr x16
    }
    fn alu(&mut self, op: Alu, wide: bool, dst: u32, src: u32) {
        let sf = if wide { 1 << 31 } else { 0 };
        let code = match op {
            Alu::Add => 0x2b000000,
            Alu::Sub | Alu::Cmp => 0x6b000000,
            Alu::And => 0x0a000000,
            Alu::Or => 0x2a000000,
            Alu::Xor => 0x4a000000,
            Alu::Adc => 0x3a000000,
            Alu::Sbb => 0x7a000000,
        };
        self.emit(sf | code | (src << 16) | (dst << 5) | if op == Alu::Cmp { 31 } else { dst });
        self.flags = if matches!(op, Alu::Sub | Alu::Cmp | Alu::Sbb) {
            Flags::Sub
        } else {
            Flags::Add
        };
        if matches!(op, Alu::And | Alu::Or | Alu::Xor) {
            self.emit(sf | 0x6a00001f | (dst << 16) | (dst << 5));
        }
    }
    pub fn alu_rr(&mut self, op: Alu, s: Size, dst: Reg, src: Reg) {
        if matches!(s, Size::B8 | Size::B16) {
            let shift = 32 - s.bytes() as u32 * 8;
            self.emit(
                0x53000000 | ((32 - shift) << 16) | ((31 - shift) << 10) | (reg(dst) << 5) | 16,
            );
            self.emit(
                0x53000000 | ((32 - shift) << 16) | ((31 - shift) << 10) | (reg(src) << 5) | 17,
            );
            self.alu(op, false, 16, 17);
            if op != Alu::Cmp {
                self.emit(0x53000000 | (shift << 16) | (31 << 10) | (16 << 5) | reg(dst));
            }
        } else {
            self.alu(op, s == Size::B64, reg(dst), reg(src));
        }
    }
    pub fn alu_ri(&mut self, op: Alu, s: Size, dst: Reg, imm: i32) {
        if matches!(op, Alu::Add | Alu::Sub | Alu::Cmp)
            && matches!(s, Size::B32 | Size::B64)
            && (0..4096).contains(&imm)
            && dst != Reg::Rsp
        {
            return self.op3_imm(op, s == Size::B64, dst, dst, imm as u32);
        }
        self.imm(17, imm as i64 as u64);
        if matches!(s, Size::B8 | Size::B16) {
            let shift = 32 - s.bytes() as u32 * 8;
            self.emit(
                0x53000000 | ((32 - shift) << 16) | ((31 - shift) << 10) | (reg(dst) << 5) | 16,
            );
            self.emit(0x53000000 | ((32 - shift) << 16) | ((31 - shift) << 10) | (17 << 5) | 17);
            self.alu(op, false, 16, 17);
            if op != Alu::Cmp {
                self.emit(0x53000000 | (shift << 16) | (31 << 10) | (16 << 5) | reg(dst));
            }
        } else {
            self.alu(op, s == Size::B64, reg(dst), 17);
        }
    }
    pub fn test_rr(&mut self, s: Size, a: Reg, b: Reg) {
        self.emit(
            if s == Size::B64 {
                0xea00001f
            } else {
                0x6a00001f
            } | (reg(b) << 16)
                | (reg(a) << 5),
        );
        self.flags = Flags::Add;
    }
    pub fn imul_rr(&mut self, s: Size, dst: Reg, src: Reg) {
        if s == Size::B64 {
            self.emit(0x9b407c00 | (reg(src) << 16) | (reg(dst) << 5) | 16); // smulh
            self.emit(0x9b007c00 | (reg(src) << 16) | (reg(dst) << 5) | reg(dst));
            self.emit(0x937ffc00 | (reg(dst) << 5) | 17); // asr #63
        } else {
            self.emit(0x9b207c00 | (reg(src) << 16) | (reg(dst) << 5) | 16); // smull
            self.mov(reg(dst), 16);
            self.emit(0x93407c00 | (reg(dst) << 5) | 17); // sxtw
        }
        self.emit(0xeb00001f | (17 << 16) | (16 << 5));
        self.flags = Flags::Mul;
    }
    pub fn mul_low(&mut self, s: Size, dst: Reg, src: Reg) {
        self.emit(
            if s == Size::B64 {
                0x9b007c00
            } else {
                0x1b007c00
            } | (reg(src) << 16)
                | (reg(dst) << 5)
                | reg(dst),
        );
    }
    pub fn imul_rri(&mut self, dst: Reg, src: Reg, imm: i32) {
        self.imm(17, imm as i64 as u64);
        self.emit(0x9b007c00 | (17 << 16) | (reg(src) << 5) | reg(dst));
    }
    pub fn mul(&mut self, s: Size, r: Reg) {
        if s == Size::B64 {
            self.emit(0x9bc07c01 | (reg(r) << 16)); // umulh x1, x0, divisor
            self.emit(0x9b007c00 | (reg(r) << 16));
            self.emit(0xf100003f); // cmp x1, #0
        } else {
            self.emit(0x9ba07c10 | (reg(r) << 16));
            self.emit(0x2a1003e0);
            self.emit(0xd360fe01); // lsr x1, x16, #32
            self.emit(0xf100003f);
        }
        self.flags = Flags::Mul;
    }
    fn divide(&mut self, s: Size, r: Reg, signed: bool) {
        self.mov(16, 0);
        let sf = if s == Size::B64 { 1 << 31 } else { 0 };
        self.emit(sf | if signed { 0x1ac00c00 } else { 0x1ac00800 } | (reg(r) << 16));
        self.emit(sf | 0x1b008001 | (reg(r) << 16) | (16 << 10)); // msub rem, quotient, divisor, dividend
    }
    pub fn div(&mut self, s: Size, r: Reg) {
        self.divide(s, r, false);
    }
    pub fn idiv(&mut self, s: Size, r: Reg) {
        self.divide(s, r, true);
    }
    pub fn sign_extend_ax(&mut self, _: Size) {}
    pub fn not(&mut self, s: Size, r: Reg) {
        self.emit(
            if s == Size::B64 {
                0xaa2003e0
            } else {
                0x2a2003e0
            } | (reg(r) << 16)
                | reg(r),
        );
    }
    pub fn neg(&mut self, s: Size, r: Reg) {
        self.emit(
            if s == Size::B64 {
                0xcb0003e0
            } else {
                0x4b0003e0
            } | (reg(r) << 16)
                | reg(r),
        );
    }
    pub fn shift_cl(&mut self, op: Shift, s: Size, r: Reg) {
        self.emit(
            if s == Size::B64 { 1 << 31 } else { 0 }
                | 0x1ac02000
                | ((match op {
                    Shift::Shl => 0,
                    Shift::Shr => 1,
                    Shift::Sar => 2,
                }) << 10)
                | (9 << 16)
                | (reg(r) << 5)
                | reg(r),
        );
    }
    pub fn shift_ri(&mut self, op: Shift, s: Size, r: Reg, imm: u8) {
        let bits = if s == Size::B64 { 64 } else { 32 };
        let imm = imm as u32 % bits;
        let (rot, end) = if op == Shift::Shl {
            ((bits - imm) % bits, bits - imm - 1)
        } else {
            (imm, bits - 1)
        };
        let code = match (s == Size::B64, op == Shift::Sar) {
            (true, true) => 0x93400000,
            (true, false) => 0xd3400000,
            (false, true) => 0x13000000,
            (false, false) => 0x53000000,
        };
        self.emit(code | (rot << 16) | (end << 10) | (reg(r) << 5) | reg(r));
    }
    fn condition(&self, c: Cond) -> u32 {
        if matches!(self.flags, Flags::Mul) {
            match c {
                Cond::O | Cond::B => return 1,
                Cond::No | Cond::Ae => return 0,
                _ => {}
            }
        }
        match c {
            Cond::E => 0,
            Cond::Ne => 1,
            Cond::O => 6,
            Cond::No => 7,
            Cond::S => 4,
            Cond::Ns => 5,
            Cond::L => 11,
            Cond::Ge => 10,
            Cond::Le => 13,
            Cond::G => 12,
            Cond::P => 6,
            Cond::Np => 7,
            Cond::B => {
                if matches!(self.flags, Flags::Add) {
                    2
                } else {
                    3
                }
            }
            Cond::Ae => {
                if matches!(self.flags, Flags::Add) {
                    3
                } else {
                    2
                }
            }
            Cond::Be => 9,
            Cond::A => 8,
        }
    }
    pub fn setcc(&mut self, c: Cond, r: Reg) {
        self.emit(0x9a9f07e0 | ((self.condition(c) ^ 1) << 12) | reg(r));
    }
    pub fn cmov(&mut self, c: Cond, dst: Reg, src: Reg) {
        self.emit(
            0x9a800000 | (reg(dst) << 16) | (self.condition(c) << 12) | (reg(src) << 5) | reg(dst),
        );
    }
    pub fn jmp(&mut self, l: Label) {
        self.fixups.push((self.code.len(), l, false));
        self.emit(0x14000000);
    }
    pub fn jcc(&mut self, c: Cond, l: Label) {
        self.fixups.push((self.code.len(), l, true));
        self.emit(0x54000000 | self.condition(c));
    }
    pub fn call_sym(&mut self, symbol: impl Into<Name>) {
        self.relocs.push(Reloc {
            offset: self.code.len() as u64,
            symbol: symbol.into(),
            kind: RelocKind::ArmBranch26,
            addend: 0,
        });
        self.emit(0x94000000);
    }
    pub fn jmp_r(&mut self, r: Reg) {
        self.emit(0xd61f0000 | (reg(r) << 5));
    }
    pub fn call_r(&mut self, r: Reg) {
        self.emit(0xd63f0000 | (reg(r) << 5));
    }
    pub fn push(&mut self, r: Reg) {
        self.emit(0xf81f0fe0 | reg(r));
        self.pushed += 1;
    }
    pub fn pop(&mut self, r: Reg) {
        self.emit(0xf84107e0 | reg(r));
        self.pushed -= 1;
    }
    pub fn ud2(&mut self) {
        self.emit(0xd4200000);
    }
    pub fn rep_movsb(&mut self) {
        let done = self.new_label();
        let tail = self.new_label();
        let chunks = self.new_label();
        let start = self.new_label();
        self.bind(chunks);
        self.alu_ri(Alu::Cmp, Size::B64, Reg::Rcx, 16);
        self.jcc(Cond::B, tail);
        self.emit(0xa8c14470); // ldp x16,x17,[x3],#16
        self.emit(0xa8814450); // stp x16,x17,[x2],#16
        self.alu_ri(Alu::Sub, Size::B64, Reg::Rcx, 16);
        self.jmp(chunks);
        self.bind(tail);
        self.test_rr(Size::B64, Reg::Rcx, Reg::Rcx);
        self.jcc(Cond::E, done);
        self.bind(start);
        self.emit(0x38401470); // ldrb w16, [x3], #1
        self.emit(0x38001450); // strb w16, [x2], #1
        self.alu_ri(Alu::Sub, Size::B64, Reg::Rcx, 1);
        self.jcc(Cond::Ne, start);
        self.bind(done);
    }
    pub fn load_f(&mut self, double: bool, x: Xmm, m: Mem) {
        let op = self.memory(
            if double { 0xfd400000 } else { 0xbd400000 },
            if double { 8 } else { 4 },
            m,
        );
        self.emit(op | x.0 as u32);
    }
    pub fn store_f(&mut self, double: bool, m: Mem, x: Xmm) {
        let op = self.memory(
            if double { 0xfd000000 } else { 0xbd000000 },
            if double { 8 } else { 4 },
            m,
        );
        self.emit(op | x.0 as u32);
    }
    pub fn fp_op(&mut self, op: u8, double: bool, dst: Xmm, src: Xmm) {
        let op = match op {
            0x58 => 0x1e202800,
            0x59 => 0x1e200800,
            0x5c => 0x1e203800,
            0x5e => 0x1e201800,
            _ => unreachable!(),
        };
        self.emit(
            op | if double { 1 << 22 } else { 0 }
                | ((src.0 as u32) << 16)
                | ((dst.0 as u32) << 5)
                | dst.0 as u32,
        );
    }
    pub fn ucomi(&mut self, double: bool, a: Xmm, b: Xmm) {
        self.emit(
            0x1e202000
                | if double { 1 << 22 } else { 0 }
                | ((b.0 as u32) << 16)
                | ((a.0 as u32) << 5),
        );
        self.flags = Flags::Float;
    }
    pub fn cvt_int_to_f(&mut self, double: bool, wide: bool, dst: Xmm, src: Reg) {
        self.emit(
            0x1e220000
                | if double { 1 << 22 } else { 0 }
                | if wide { 1 << 31 } else { 0 }
                | (reg(src) << 5)
                | dst.0 as u32,
        );
    }
    pub fn cvt_f_to_int(&mut self, double: bool, wide: bool, dst: Reg, src: Xmm) {
        self.emit(
            0x1e380000
                | if double { 1 << 22 } else { 0 }
                | if wide { 1 << 31 } else { 0 }
                | ((src.0 as u32) << 5)
                | reg(dst),
        );
    }
    pub fn cvt_f_f(&mut self, to_double: bool, dst: Xmm, src: Xmm) {
        self.emit(
            if to_double { 0x1e22c000 } else { 0x1e624000 } | ((src.0 as u32) << 5) | dst.0 as u32,
        );
    }
    pub fn movq_to_xmm(&mut self, wide: bool, dst: Xmm, src: Reg) {
        self.emit(if wide { 0x9e670000 } else { 0x1e270000 } | (reg(src) << 5) | dst.0 as u32);
    }
    pub fn movq_from_xmm(&mut self, wide: bool, dst: Reg, src: Xmm) {
        self.emit(if wide { 0x9e660000 } else { 0x1e260000 } | ((src.0 as u32) << 5) | reg(dst));
    }
}
