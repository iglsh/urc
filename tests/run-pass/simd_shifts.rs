#![feature(repr_simd, core_intrinsics)]
#![allow(internal_features)]
use core::intrinsics::simd::{simd_shl, simd_shr};
unsafe extern "C" {
    fn puts(value: *const u8) -> i32;
}

macro_rules! case {
    ($name:ident, $ty:ty, $values:expr, $counts:expr) => {
        case!($name, $ty, $values, $counts, 4);
    };
    ($name:ident, $ty:ty, $values:expr, $counts:expr, $lanes:expr) => {
        mod $name {
            use super::*;
            #[repr(simd)]
            #[derive(Copy, Clone)]
            struct V([$ty; $lanes]);
            pub fn run() {
                let values: [$ty; $lanes] = std::hint::black_box($values);
                let counts: [$ty; $lanes] = std::hint::black_box($counts);
                let left: [$ty; $lanes] =
                    unsafe { core::mem::transmute(simd_shl(V(values), V(counts))) };
                let right: [$ty; $lanes] =
                    unsafe { core::mem::transmute(simd_shr(V(values), V(counts))) };
                let mut i = 0;
                while i < $lanes {
                    assert!(left[i] == values[i] << counts[i]);
                    assert!(right[i] == values[i] >> counts[i]);
                    i += 1;
                }
            }
        }
    };
}
case!(signed_byte, i8, [i8::MIN, -1, 1, i8::MAX], [0, 1, 7, 6]);
case!(
    signed_half,
    i16,
    [i16::MIN, -91, 1, i16::MAX],
    [15, 4, 0, 1]
);
case!(signed_word, i32, [i32::MIN, -1, 0, i32::MAX], [31, 7, 0, 1]);
case!(
    signed_wide,
    i64,
    [i64::MIN, -7, 1, i64::MAX],
    [63, 1, 32, 0]
);
case!(byte, u8, [0x80, u8::MAX, 1, 127], [7, 4, 6, 0]);
case!(half, u16, [0x8000, u16::MAX, 1, 0], [15, 9, 0, 1]);
case!(word, u32, [0x80000000, u32::MAX, 1, 0], [31, 16, 1, 0]);
case!(
    wide,
    u64,
    [0x8000000000000000, u64::MAX, 1, 0],
    [63, 9, 32, 0]
);
case!(
    signed_bytes8,
    i8,
    [i8::MIN, -64, -1, 0, 1, 17, 64, i8::MAX],
    [0, 1, 2, 3, 4, 5, 6, 7],
    8
);
case!(
    bytes8,
    u8,
    [128, 64, 255, 0, 1, 17, 64, 127],
    [0, 1, 2, 3, 4, 5, 6, 7],
    8
);
case!(signed_bytes16, i8, [-1; 16], [7; 16], 16);
case!(bytes16, u8, [255; 16], [7; 16], 16);
case!(single_wide, i64, [i64::MIN], [63], 1);
case!(single_byte, i8, [i8::MIN], [7], 1);
fn main() {
    signed_bytes8::run();
    bytes8::run();
    signed_bytes16::run();
    bytes16::run();
    single_wide::run();
    single_byte::run();
    signed_byte::run();
    signed_half::run();
    signed_word::run();
    signed_wide::run();
    byte::run();
    half::run();
    word::run();
    wide::run();
    unsafe {
        puts(b"SIMD shifts passed\0".as_ptr());
    }
}
