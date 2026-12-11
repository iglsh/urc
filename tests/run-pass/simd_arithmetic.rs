#![feature(repr_simd, core_intrinsics)]
#![allow(internal_features)]
use core::intrinsics::simd::{simd_add, simd_mul, simd_sub};
unsafe extern "C" {
    fn puts(value: *const u8) -> i32;
}
macro_rules! integer {
    ($name:ident, $ty:ty, $a:expr, $b:expr) => {
        fn $name() {
            #[repr(simd)]
            #[derive(Copy, Clone)]
            struct V([$ty; 4]);
            let a: [$ty; 4] = std::hint::black_box($a);
            let b: [$ty; 4] = std::hint::black_box($b);
            let add: [$ty; 4] = unsafe { core::mem::transmute(simd_add(V(a), V(b))) };
            let sub: [$ty; 4] = unsafe { core::mem::transmute(simd_sub(V(a), V(b))) };
            let mul: [$ty; 4] = unsafe { core::mem::transmute(simd_mul(V(a), V(b))) };
            let mut i = 0;
            while i < 4 {
                assert!(add[i] == a[i].wrapping_add(b[i]));
                assert!(sub[i] == a[i].wrapping_sub(b[i]));
                assert!(mul[i] == a[i].wrapping_mul(b[i]));
                i += 1;
            }
        }
    };
}
integer!(i8_math, i8, [i8::MIN, -1, 17, i8::MAX], [-1, 2, 9, i8::MAX]);
integer!(
    i16_math,
    i16,
    [i16::MIN, -1, 317, i16::MAX],
    [-1, 2, 900, i16::MAX]
);
integer!(
    i32_math,
    i32,
    [i32::MIN, -1, 987654321, i32::MAX],
    [-1, 2, 987654321, i32::MAX]
);
integer!(
    i64_math,
    i64,
    [i64::MIN, -1, 0x123456789abcdef, i64::MAX],
    [-1, 2, 0x123456789abcdef, i64::MAX]
);
integer!(u8_math, u8, [0, 1, 17, u8::MAX], [1, 255, 9, u8::MAX]);
integer!(
    u16_math,
    u16,
    [0, 1, 317, u16::MAX],
    [1, 65535, 900, u16::MAX]
);
integer!(
    u32_math,
    u32,
    [0, 1, 987654321, u32::MAX],
    [1, u32::MAX, 987654321, u32::MAX]
);
integer!(
    u64_math,
    u64,
    [0, 1, 0x123456789abcdef, u64::MAX],
    [1, u64::MAX, 0x123456789abcdef, u64::MAX]
);
macro_rules! float {
    ($name:ident, $ty:ty) => {
        fn $name() {
            #[repr(simd)]
            #[derive(Copy, Clone)]
            struct V([$ty; 4]);
            let a: [$ty; 4] = std::hint::black_box([-3.5, -0.0, 1.5, 0.0]);
            let b: [$ty; 4] = std::hint::black_box([2.0, 2.0, 3.0, <$ty>::INFINITY]);
            let add: [$ty; 4] = unsafe { core::mem::transmute(simd_add(V(a), V(b))) };
            let sub: [$ty; 4] = unsafe { core::mem::transmute(simd_sub(V(a), V(b))) };
            let mul: [$ty; 4] = unsafe { core::mem::transmute(simd_mul(V(a), V(b))) };
            let mut i = 0;
            while i < 4 {
                assert!(add[i].to_bits() == (a[i] + b[i]).to_bits());
                assert!(sub[i].to_bits() == (a[i] - b[i]).to_bits());
                if i < 3 {
                    assert!(mul[i].to_bits() == (a[i] * b[i]).to_bits());
                } else {
                    assert!(mul[i].is_nan());
                }
                i += 1;
            }
        }
    };
}
float!(single, f32);
float!(double, f64);
fn main() {
    i8_math();
    i16_math();
    i32_math();
    i64_math();
    u8_math();
    u16_math();
    u32_math();
    u64_math();
    single();
    double();
    unsafe {
        puts(b"SIMD arithmetic passed\0".as_ptr());
    }
}
