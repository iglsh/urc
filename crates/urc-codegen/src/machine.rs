//! Instruction selection shared by the stack-based MIR emitter. Register names
//! are virtual roles inherited from the original x86 backend; ARM maps them to
//! caller-saved registers and never uses Apple's reserved x18 register.
pub use crate::x86_64::asm::{Alu, Cond, Label, Mem, Reg, Reloc, Shift, Size, Xmm, mem};
use crate::{aarch64, x86_64};
use urc_span::Symbol as Name;
use urc_span::target::Arch;

pub enum Asm {
    X86(x86_64::asm::Asm),
    Arm(aarch64::Asm),
}

macro_rules! forward {
    ($($name:ident($($arg:ident: $ty:ty),*) $(-> $out:ty)?;)*) => {$ (
        pub fn $name(&mut self, $($arg: $ty),*) $(-> $out)? {
            match self {
                Self::X86(a) => a.$name($($arg),*),
                Self::Arm(a) => a.$name($($arg),*),
            }
        }
    )*};
}

impl Asm {
    pub fn new(arch: Arch) -> Self {
        match arch {
            Arch::X86_64 => Self::X86(x86_64::asm::Asm::new()),
            Arch::Aarch64 => Self::Arm(aarch64::Asm::default()),
            _ => unreachable!("target validated before code generation"),
        }
    }
    pub fn parts(self) -> (Vec<u8>, Vec<Reloc>) {
        match self {
            Self::X86(a) => (a.code, a.relocs),
            Self::Arm(a) => (a.code, a.relocs),
        }
    }
    pub fn prologue(&mut self) -> usize {
        match self {
            Self::Arm(a) => a.prologue(),
            Self::X86(a) => {
                a.push(Reg::Rbp);
                a.mov_rr(Size::B64, Reg::Rbp, Reg::Rsp);
                a.alu_ri(Alu::Sub, Size::B64, Reg::Rsp, 0x7fff_fff0);
                a.code.len() - 4
            }
        }
    }
    /// Pairs of registers and of floating-point registers.
    pub fn save_registers(&mut self, saved: (u8, u8)) {
        if let Self::Arm(a) = self {
            a.save_registers(saved.0 as usize, saved.1 as usize);
        }
    }
    pub fn restore_registers(&mut self, saved: (u8, u8)) {
        if let Self::Arm(a) = self {
            a.restore_registers(saved.0 as usize, saved.1 as usize);
        }
    }
    /// For frames that could reach past the stack's guard page. Adds code at the end.
    pub fn probe_frame(&mut self, offset: usize, frame: i32) {
        match self {
            Self::Arm(a) => a.probe_frame(offset, frame),
            Self::X86(a) => {
                let start = offset - 3;
                let jump = |from: usize, to: usize| (to as i64 - from as i64) as i32;
                let probe = a.code.len();
                a.code[start] = 0xe9;
                a.code[start + 1..start + 5].copy_from_slice(&jump(start + 5, probe).to_le_bytes());
                a.code.extend([0x4c, 0x8d, 0x9c, 0x24]); // lea r11, [rsp - frame]
                a.code.extend((-frame).to_le_bytes());
                a.code.extend([0x48, 0x81, 0xec, 0, 0x10, 0, 0]); // sub rsp, 4096
                a.code.extend([0x48, 0xc7, 0x04, 0x24, 0, 0, 0, 0]); // mov qword [rsp], 0
                a.code.extend([0x4c, 0x39, 0xdc]); // cmp rsp, r11
                a.code.extend([0x77, 0xec]); // ja
                a.code.extend([0x4c, 0x89, 0xdc]); // mov rsp, r11
                let end = a.code.len() + 5;
                a.code.push(0xe9);
                a.code.extend(jump(end, offset + 4).to_le_bytes());
            }
        }
    }
    pub fn patch_frame(&mut self, offset: usize, frame: i32) {
        match self {
            Self::Arm(a) => a.patch_frame(offset, frame),
            Self::X86(a) => a.code[offset..offset + 4].copy_from_slice(&frame.to_le_bytes()),
        }
    }
    pub fn epilogue(&mut self) {
        match self {
            Self::Arm(a) => a.epilogue(),
            Self::X86(a) => {
                a.mov_rr(Size::B64, Reg::Rsp, Reg::Rbp);
                a.pop(Reg::Rbp);
                a.ret();
            }
        }
    }
    /// Where a bound label is, once the code is finished.
    pub fn offset(&self, l: Label) -> u32 {
        match self {
            Self::Arm(a) => a.offset(l),
            Self::X86(a) => a.offset(l),
        }
    }
    pub fn len(&self) -> usize {
        match self {
            Self::Arm(a) => a.code.len(),
            Self::X86(a) => a.code.len(),
        }
    }
    /// `Rax` = the address of a thread-local.
    pub fn thread_local(&mut self, symbol: impl Into<Name>, apple: bool) {
        match self {
            Self::Arm(a) => a.thread_local(symbol),
            Self::X86(a) => a.thread_local(symbol, apple),
        }
    }
    pub fn breakpoint(&mut self) {
        match self {
            Self::Arm(a) => a.emit(0xd420_0020),
            Self::X86(a) => a.code.push(0xcc),
        }
    }
    pub fn push_bytes(&self) -> i32 {
        if matches!(self, Self::Arm(_)) { 16 } else { 8 }
    }
    /// Return false when the target needs the scalar lane fallback.
    pub fn simd_shift(
        &mut self,
        dst: Mem,
        left: Mem,
        right: Mem,
        bytes: u64,
        lane: u64,
        op: Shift,
    ) -> bool {
        match self {
            Self::Arm(a) => a.simd_shift(dst, left, right, bytes, lane, op),
            Self::X86(_) => false,
        }
    }
    forward! {
        new_label() -> Label;
        bind(l: Label);
        finish();
        mov_rr(s: Size, dst: Reg, src: Reg);
        load(s: Size, dst: Reg, m: Mem);
        atomic_load(s: Size, dst: Reg, ptr: Reg);
        atomic_store(s: Size, ptr: Reg, value: Reg);
        atomic_fence();
        copy_128(dst: Mem, src: Mem);
        atomic_cmpxchg(s: Size, ptr: Reg, value: Reg, success: Reg);
        store(s: Size, m: Mem, src: Reg);
        mov_ri(dst: Reg, imm: u64);
        store_imm(s: Size, m: Mem, imm: i32);
        load_zx(from: Size, dst: Reg, m: Mem);
        load_sx(from: Size, dst: Reg, m: Mem);
        zx_rr(from: Size, dst: Reg, src: Reg);
        sx_rr(from: Size, dst: Reg, src: Reg);
        lea(dst: Reg, m: Mem);
        lea_rip(dst: Reg, symbol: impl Into<Name>, addend: i64);
        alu_rr(op: Alu, s: Size, dst: Reg, src: Reg);
        alu_ri(op: Alu, s: Size, dst: Reg, imm: i32);
        test_rr(s: Size, a: Reg, b: Reg);
        imul_rr(s: Size, dst: Reg, src: Reg);
        mul_low(s: Size, dst: Reg, src: Reg);
        trailing_zeros(dst: Reg, src: Reg);
        leading_zeros(dst: Reg, src: Reg);
        reverse_bits(dst: Reg, src: Reg);
        swap_bytes(dst: Reg, src: Reg);
        imul_rri(dst: Reg, src: Reg, imm: i32);
        not(s: Size, r: Reg);
        neg(s: Size, r: Reg);
        mul(s: Size, r: Reg);
        div(s: Size, r: Reg);
        idiv(s: Size, r: Reg);
        sign_extend_ax(s: Size);
        shift_cl(op: Shift, s: Size, r: Reg);
        shift_ri(op: Shift, s: Size, r: Reg, imm: u8);
        setcc(c: Cond, r: Reg);
        cmov(c: Cond, dst: Reg, src: Reg);
        jmp(l: Label);
        jcc(c: Cond, l: Label);
        call_sym(symbol: impl Into<Name>);
        call_r(r: Reg);
        jmp_r(r: Reg);
        push(r: Reg);
        pop(r: Reg);
        ud2();
        rep_movsb();
        load_f(double: bool, x: Xmm, m: Mem);
        store_f(double: bool, m: Mem, x: Xmm);
        fp_op(op: u8, double: bool, dst: Xmm, src: Xmm);
        ucomi(double: bool, a: Xmm, b: Xmm);
        cvt_int_to_f(double: bool, wide: bool, dst: Xmm, src: Reg);
        cvt_f_to_int(double: bool, wide: bool, dst: Reg, src: Xmm);
        cvt_f_f(to_double: bool, dst: Xmm, src: Xmm);
        movq_to_xmm(wide: bool, dst: Xmm, src: Reg);
        movq_from_xmm(wide: bool, dst: Reg, src: Xmm);
    }
}
