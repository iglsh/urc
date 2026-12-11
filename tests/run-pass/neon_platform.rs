#![feature(stdarch_arm_barrier)]
unsafe extern "C" {
    fn puts(value: *const u8) -> i32;
}
#[cfg(target_arch = "aarch64")]
fn shift_right<const N: i32>(
    value: core::arch::aarch64::uint8x16_t,
) -> core::arch::aarch64::uint8x16_t {
    unsafe { core::arch::aarch64::vshrq_n_u8(value, N) }
}
#[cfg(target_arch = "aarch64")]
fn check() {
    use core::arch::aarch64::*;
    unsafe {
        __dmb(ISH);
        __dsb(SY);
        __isb(SY);
        let left = core::mem::transmute([i32::MIN, i32::MAX]);
        let result: [i32; 2] = core::mem::transmute(vqdmulh_s32(left, left));
        assert!(result == [i32::MAX, i32::MAX - 1]);
        let left = core::mem::transmute([i32::MIN, i32::MAX, 1073741824, -1073741824]);
        let right = core::mem::transmute([i32::MIN, i32::MAX, 1073741824, 1073741824]);
        let result: [i32; 4] = core::mem::transmute(vqdmulhq_s32(left, right));
        assert!(result == [i32::MAX, i32::MAX - 1, 536870912, -536870912]);
        let left = core::mem::transmute([i16::MIN, i16::MAX, 16384, -16384, 1, -1, 30000, -30000]);
        let right = core::mem::transmute([i16::MIN, i16::MAX, 16384, 16384, 1, 1, 20000, 20000]);
        let result: [i16; 8] = core::mem::transmute(vqdmulhq_s16(left, right));
        assert!(result == [i16::MAX, i16::MAX - 1, 8192, -8192, 0, -1, 18310, -18311]);
        let left = core::mem::transmute([0u8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]);
        let right = core::mem::transmute([
            31u8, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16,
        ]);
        let result: [u8; 16] = core::mem::transmute(vpmaxq_u8(left, right));
        assert!(result == [1, 3, 5, 7, 9, 11, 13, 15, 31, 29, 27, 25, 23, 21, 19, 17]);
        let source = vdupq_n_u8(0xFC);
        let result: [u8; 16] = core::mem::transmute(shift_right::<4>(source));
        assert!(result == [15; 16]);
        const BASE: i32 = 2;
        let result: [u8; 16] = core::mem::transmute(vshrq_n_u8(source, BASE + 1));
        assert!(result == [31; 16]);
    }
}
fn main() {
    core::hint::spin_loop();
    #[cfg(target_arch = "aarch64")]
    check();
    unsafe {
        puts(b"platform SIMD passed\0".as_ptr());
    }
}
