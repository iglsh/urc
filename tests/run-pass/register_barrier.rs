#![feature(repr_simd)]
#![allow(internal_features)]
fn pointer<T>(mut value: *const T) -> *const T {
    unsafe {
        core::arch::asm!("/*{0}*/",inout(reg) value);
    }
    value
}
fn identity(x: u32) -> u32 {
    x
}
#[cfg(target_arch = "aarch64")]
#[repr(simd)]
#[derive(Clone, Copy)]
struct Vector([i32; 4]);
fn main() {
    #[cfg(target_arch = "aarch64")]
    unsafe {
        let mut vector = Vector([1, -2, 3, -4]);
        core::arch::asm!("/*{:v}*/",inout(vreg) vector);
        let lanes: [i32; 4] = core::mem::transmute(vector);
        assert!(lanes == [1, -2, 3, -4]);
    }

    let value = 123u64;
    let mut p = pointer(&value);
    let mut apply = || unsafe {
        core::arch::asm!("/*{0}*/",inout(reg) p);
    };
    apply();
    let mut n = 42u64;
    let mut narrow = -7i32;
    unsafe {
        #[cfg(target_arch = "aarch64")]
        core::arch::asm!("/*{0:w}*/",inout(reg) narrow);
        #[cfg(target_arch = "x86_64")]
        core::arch::asm!("/*{0:e}*/",inout(reg) narrow);
    }
    assert!(narrow == -7);
    let mut float = 2.5f64;
    let mut f: fn(u32) -> u32 = identity;
    unsafe {
        core::arch::asm!("/*{0}*/",inout(reg) n);
        core::arch::asm!("/*{0}*/",inout(reg) float);
        core::arch::asm!("/*{0}*/",inout(reg) f);
        println!(
            "{} {n} {} {}",
            *p,
            float.to_bits() == 2.5f64.to_bits(),
            f(7)
        );
    }
}
