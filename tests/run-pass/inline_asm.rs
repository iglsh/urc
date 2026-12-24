// `asm!` with register operands, clobbers, constants, symbols and labels, `global_asm!`, and
// naked functions, on the two architectures urc generates code for.
use core::arch::{asm, global_asm, naked_asm};
use core::mem::MaybeUninit;

static COUNTER: u64 = 77;

extern "C" fn triple(x: u64) -> u64 {
    x * 3
}

trait Scale {
    const BY: i32;
}
struct Seven;
impl Scale for Seven {
    const BY: i32 = 7;
}

#[cfg(target_arch = "aarch64")]
mod arch {
    use super::*;

    pub fn add(a: u64, b: u64) -> u64 {
        let sum: u64;
        unsafe {
            asm!("add {sum}, {a}, {b}", a = in(reg) a, b = in(reg) b, sum = lateout(reg) sum)
        };
        sum
    }
    pub fn divide(a: u32, b: u32) -> (u32, u32) {
        let (mut q, r) = (a, b);
        let rest;
        unsafe {
            asm!(
                "udiv {t:w}, {q:w}, {r:w}",
                "msub {rest:w}, {t:w}, {r:w}, {q:w}",
                "mov {q:w}, {t:w}",
                t = out(reg) _, q = inout(reg) q, r = in(reg) r, rest = out(reg) rest,
                options(pure, nomem, nostack),
            )
        };
        (q, rest)
    }
    pub fn scaled<T: Scale>(x: i64) -> i64 {
        let mut out = x;
        unsafe {
            asm!("mov {t}, #{by}", "mul {0}, {0}, {t}", inout(reg) out, t = out(reg) _, by = const T::BY + 1)
        };
        out
    }
    pub fn explicit(x: u64) -> (u64, u64) {
        let (a, b);
        unsafe {
            asm!("mov x21, x3", "add x0, x3, #1", in("x3") x, out("x0") a, out("x21") b, out("d9") _)
        };
        (a, b)
    }
    pub fn call(x: u64) -> u64 {
        let r;
        unsafe { asm!("bl {f}", f = sym triple, inlateout("x0") x => r, clobber_abi("C")) };
        r
    }
    #[cfg(target_os = "macos")]
    pub fn load() -> u64 {
        let r: u64;
        unsafe {
            asm!("adrp {r}, {s}@PAGE", "ldr {r}, [{r}, {s}@PAGEOFF]", r = out(reg) r, s = sym COUNTER)
        };
        r
    }
    #[cfg(not(target_os = "macos"))]
    pub fn load() -> u64 {
        let r: u64;
        unsafe {
            asm!("adrp {r}, {s}", "ldr {r}, [{r}, :lo12:{s}]", r = out(reg) r, s = sym COUNTER)
        };
        r
    }
    pub fn sign(x: i64) -> &'static str {
        unsafe {
            asm!(
                "cmp {0}, #0", "b.eq {1}", "b.lt {2}",
                in(reg) x, label { return "zero" }, label { return "negative" },
            );
        }
        "positive"
    }
    pub fn halves(x: f64) -> (f64, f32) {
        let (d, s): (f64, f32);
        unsafe {
            asm!("fmov {h:d}, #0.5", "fmul {d:d}, {x:d}, {h:d}", "fcvt {s:s}, {d:d}",
                x = in(vreg) x, h = out(vreg) _, d = out(vreg) d, s = lateout(vreg_low16) s)
        };
        (d, s)
    }
    pub fn partly(x: u16) -> u16 {
        let mut out = MaybeUninit::<u16>::uninit();
        unsafe {
            asm!("strh {0:w}, [{1}]", in(reg) x, in(reg) out.as_mut_ptr());
            out.assume_init()
        }
    }
    #[unsafe(naked)]
    pub extern "C" fn plus<const N: i32>(_: i32) -> i32 {
        naked_asm!("add w0, w0, #{}", "ret", const N)
    }
    #[cfg(target_os = "macos")]
    global_asm!(".globl _from_global_asm", "_from_global_asm:", "add x0, x0, #{}", "b {}", const 2, sym triple);
    #[cfg(not(target_os = "macos"))]
    global_asm!(".globl from_global_asm", "from_global_asm:", "add x0, x0, #{}", "b {}", const 2, sym triple);
}

#[cfg(target_arch = "x86_64")]
mod arch {
    use super::*;

    pub fn add(a: u64, b: u64) -> u64 {
        let sum: u64;
        unsafe {
            asm!("lea {sum}, [{a} + {b}]", a = in(reg) a, b = in(reg) b, sum = lateout(reg) sum)
        };
        sum
    }
    pub fn divide(a: u32, b: u32) -> (u32, u32) {
        let (q, r);
        unsafe {
            asm!("div {:e}", in(reg) b, inout("eax") a => q, inout("edx") 0 => r, options(pure, nomem, nostack))
        };
        (q, r)
    }
    pub fn scaled<T: Scale>(x: i64) -> i64 {
        let mut out = x;
        unsafe {
            asm!("imulq ${by}, {0}, {0}", inout(reg) out, by = const T::BY + 1, options(att_syntax))
        };
        out
    }
    pub fn explicit(x: u64) -> (u64, u64) {
        let (a, b);
        unsafe {
            asm!("mov r12, rcx", "lea rax, [rcx + 1]", in("rcx") x, out("rax") a, out("r12") b, out("xmm9") _)
        };
        (a, b)
    }
    pub fn call(x: u64) -> u64 {
        let r;
        unsafe {
            asm!("call {f}", f = sym triple, in("rdi") x, lateout("rax") r, clobber_abi("C"))
        };
        r
    }
    pub fn load() -> u64 {
        let r: u64;
        unsafe { asm!("mov {}, [rip + {}]", out(reg) r, sym COUNTER) };
        r
    }
    pub fn sign(x: i64) -> &'static str {
        unsafe {
            asm!(
                "test {0}, {0}", "jz {1}", "js {2}",
                in(reg) x, label { return "zero" }, label { return "negative" },
            );
        }
        "positive"
    }
    pub fn halves(x: f64) -> (f64, f32) {
        let half = 0.5f64;
        let (mut d, s): (f64, f32) = (x, 0.0);
        let mut s = s;
        unsafe {
            asm!("mulsd {d}, {h}", "cvtsd2ss {s}, {d}", h = in(xmm_reg) half, d = inout(xmm_reg) d, s = inout(xmm_reg) s)
        };
        (d, s)
    }
    pub fn partly(x: u16) -> u16 {
        let mut out = MaybeUninit::<u16>::uninit();
        unsafe {
            asm!("mov word ptr [{1}], {0:x}", in(reg) x, in(reg) out.as_mut_ptr());
            out.assume_init()
        }
    }
    #[unsafe(naked)]
    pub extern "C" fn plus<const N: i32>(_: i32) -> i32 {
        naked_asm!("lea eax, [rdi + {}]", "ret", const N)
    }
    #[cfg(target_os = "macos")]
    global_asm!(".globl _from_global_asm", "_from_global_asm:", "add rdi, {}", "jmp {}", const 2, sym triple);
    #[cfg(not(target_os = "macos"))]
    global_asm!(".globl from_global_asm", "from_global_asm:", "add rdi, {}", "jmp {}", const 2, sym triple);
}

unsafe extern "C" {
    fn from_global_asm(x: u64) -> u64;
}

macro_rules! copied {
    ($reg:ident, $value:expr) => {{
        let mut x = $value;
        unsafe { asm!(concat!("/* {", "0", "} */"), inout($reg) x, options(nostack)) };
        x
    }};
}

fn never(stop: bool) -> u32 {
    if stop {
        #[cfg(target_arch = "aarch64")]
        unsafe {
            asm!("mov w0, #0", "b {}", sym exit, options(noreturn))
        }
        #[cfg(target_arch = "x86_64")]
        unsafe {
            asm!("xor edi, edi", "call {}", sym exit, options(noreturn))
        }
    }
    5
}

unsafe extern "C" {
    fn exit(code: i32) -> !;
}

fn main() {
    use arch::*;
    println!("{} {:?}", add(40, 2), divide(47, 5));
    println!("{} {:?} {}", scaled::<Seven>(-3), explicit(9), call(14));
    println!("{} {} {} {}", load(), sign(0), sign(-5), sign(5));
    println!("{:?} {}", halves(5.0), partly(0xabcd));
    println!("{} {}", plus::<5>(1), plus::<{ -2 }>(1));
    println!("{}", unsafe { from_global_asm(5) });
    println!("{} {}", copied!(reg, 7u32), copied!(reg, 1.5f64 as u64));
    let doubled = {
        let mut total = 0u64;
        let mut step = |x| total = add(total, x);
        step(3);
        step(4);
        total
    };
    println!("{doubled} {}", never(false));
    use std::io::Write;
    std::io::stdout().flush().unwrap();
    never(true);
    println!("unreachable");
}
