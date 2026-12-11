#![feature(repr_simd, core_intrinsics)]
#![allow(internal_features)]
use core::intrinsics::simd::*;

unsafe extern "C" {
    fn printf(format: *const u8, ...) -> i32;
}
#[repr(simd)]
#[derive(Clone, Copy)]
struct I8x16([i8; 16]);
#[repr(simd)]
#[derive(Clone, Copy)]
struct U8x16([u8; 16]);
#[repr(simd)]
#[derive(Clone, Copy)]
struct I16x4([i16; 4]);
#[repr(simd)]
#[derive(Clone, Copy)]
struct I32x4([i32; 4]);
#[repr(simd)]
#[derive(Clone, Copy)]
struct I64x2([i64; 2]);
#[repr(simd)]
#[derive(Clone, Copy)]
struct F32x4([f32; 4]);

fn main() {
    unsafe {
        let splat: I16x4 = simd_splat(-231i16);
        assert!(splat.0[0] == -231 && splat.0[3] == -231);
        let wide_splat: I64x2 = simd_splat(-1234567890123i64);
        assert!(wide_splat.0[0] == -1234567890123 && wide_splat.0[1] == -1234567890123);
        let float_splat: F32x4 = simd_splat(-1.25f32);
        assert!(float_splat.0[0] == -1.25 && float_splat.0[3] == -1.25);
        let a = I8x16([-128, -1, 0, 1, 127, -64, 64, -2, 2, -3, 4, -5, 6, -7, 8, -9]);
        let z = I8x16([0; 16]);
        assert_eq!(simd_reduce_min::<_, i8>(a), -128);
        assert_eq!(simd_reduce_max::<_, i8>(a), 127);
        let negative = I64x2([-7, -3]);
        assert_eq!(simd_reduce_max::<_, i64>(negative), -3);
        let lt: I8x16 = simd_lt(a, z);
        let le: I8x16 = simd_le(a, z);
        let gt: I8x16 = simd_gt(a, z);
        let ge: I8x16 = simd_ge(a, z);
        let eq: I8x16 = simd_eq(a, z);
        let ne: I8x16 = simd_ne(a, z);
        assert!(simd_reduce_any(lt) && !simd_reduce_all(lt));
        assert!(!simd_reduce_any(z) && !simd_reduce_all(z));
        assert!(simd_reduce_any(I8x16([-1; 16])) && simd_reduce_all(I8x16([-1; 16])));
        assert!(simd_reduce_all(I16x4([-1; 4])) && !simd_reduce_any(I16x4([0; 4])));
        assert!(!simd_reduce_all(I32x4([-1, 0, -1, -1])));
        assert!(simd_reduce_any(I64x2([0, -1])) && !simd_reduce_all(I64x2([0, -1])));
        printf(
            "%u %u %u %u %u %u\n\0" as *const str as *const u8,
            simd_bitmask::<_, u16>(lt) as u32,
            simd_bitmask::<_, u16>(le) as u32,
            simd_bitmask::<_, u16>(gt) as u32,
            simd_bitmask::<_, u16>(ge) as u32,
            simd_bitmask::<_, u16>(eq) as u32,
            simd_bitmask::<_, u16>(ne) as u32,
        );
        let u = U8x16([
            0, 127, 128, 255, 0, 127, 128, 255, 0, 127, 128, 255, 0, 127, 128, 255,
        ]);
        let unsigned: I8x16 = simd_lt(u, U8x16([128; 16]));
        assert_eq!(simd_reduce_min::<_, u8>(u), 0);
        assert_eq!(simd_reduce_max::<_, u8>(u), 255);
        let saturated = simd_saturating_sub(u, U8x16([128; 16]));
        assert_eq!(simd_extract::<_, u8>(saturated, 0), 0);
        assert_eq!(simd_extract::<_, u8>(saturated, 3), 127);
        let upper = simd_saturating_add(a, I8x16([100; 16]));
        let lower = simd_saturating_sub(a, I8x16([100; 16]));
        assert_eq!(simd_extract::<_, i8>(upper, 4), 127);
        assert_eq!(simd_extract::<_, i8>(lower, 0), -128);
        let inverse = simd_xor(simd_and(a, I8x16([-1; 16])), I8x16([-1; 16]));
        printf(
            "%u %u %u\n\0" as *const str as *const u8,
            simd_bitmask::<_, u16>(unsigned) as u32,
            simd_bitmask::<_, u16>(inverse) as u32,
            simd_bitmask::<_, u16>(simd_or(a, I8x16([-1; 16]))) as u32,
        );
        let half: I16x4 = simd_lt(I16x4([-32768, 32767, 0, -1]), I16x4([0; 4]));
        let word: I32x4 = simd_lt(I32x4([-2147483648, 2147483647, 0, -1]), I32x4([0; 4]));
        let wide: I64x2 = simd_lt(
            I64x2([-9223372036854775808, 9223372036854775807]),
            I64x2([0; 2]),
        );
        printf(
            "%u %u %u\n\0" as *const str as *const u8,
            simd_bitmask::<_, u8>(half) as u32,
            simd_bitmask::<_, u8>(word) as u32,
            simd_bitmask::<_, u8>(wide) as u32,
        );
    }
}
