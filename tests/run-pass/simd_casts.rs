#![feature(repr_simd, core_intrinsics)]
#![allow(internal_features)]
use core::intrinsics::simd::simd_cast;
unsafe extern "C" {
    fn puts(value: *const u8) -> i32;
}

macro_rules! case {
    ($name:ident, $from:ty, $to:ty, $values:expr, $expected:expr) => {
        fn $name() {
            #[repr(simd)]
            #[derive(Copy, Clone)]
            struct From([$from; 4]);
            #[repr(simd)]
            #[derive(Copy, Clone)]
            struct To([$to; 4]);
            let values: [$from; 4] = std::hint::black_box($values);
            let expected: [$to; 4] = $expected;
            let actual: [$to; 4] = unsafe {
                let converted: To = simd_cast(From(values));
                core::mem::transmute(converted)
            };
            let mut i = 0;
            while i < 4 {
                assert!(actual[i] == expected[i]);
                i += 1;
            }
        }
    };
}
case!(
    signed_extend,
    i8,
    i64,
    [-128, -1, 0, 127],
    [-128, -1, 0, 127]
);
case!(
    signed_to_unsigned,
    i16,
    u64,
    [-32768, -1, 0, 32767],
    [18446744073709518848, u64::MAX, 0, 32767]
);
case!(
    unsigned_extend,
    u8,
    i16,
    [0, 127, 128, 255],
    [0, 127, 128, 255]
);
case!(
    word_extend,
    u32,
    i64,
    [0, 1, 0x80000000, u32::MAX],
    [0, 1, 2147483648, 4294967295]
);
case!(
    half_extend,
    u16,
    u32,
    [0, 1, 32768, 65535],
    [0, 1, 32768, 65535]
);
case!(
    signed_word_extend,
    i32,
    i64,
    [i32::MIN, -1, 0, i32::MAX],
    [-2147483648, -1, 0, 2147483647]
);
case!(narrow_byte, u16, u8, [0, 255, 256, 65535], [0, 255, 0, 255]);
case!(
    narrow_signed,
    i64,
    i8,
    [i64::MIN, -129, -1, i64::MAX],
    [0, 127, -1, -1]
);
case!(
    narrow_half,
    u32,
    i16,
    [0, 32768, 65535, u32::MAX],
    [0, -32768, -1, -1]
);
case!(
    narrow_word,
    u64,
    u32,
    [0, 0x100000000, u64::MAX, 17],
    [0, 0, u32::MAX, 17]
);
case!(
    same_width,
    u64,
    i64,
    [0, 0x7fffffffffffffff, 0x8000000000000000, u64::MAX],
    [0, i64::MAX, i64::MIN, -1]
);
case!(
    unsigned_float,
    u64,
    f64,
    [0, 1, 0x8000000000000000, u64::MAX],
    [0.0, 1.0, 9223372036854775808.0, 18446744073709551616.0]
);
case!(
    unsigned_single,
    u64,
    f32,
    [0, 1, 0x8000000000000000, u64::MAX],
    [0.0, 1.0, 9223372036854775808.0, 18446744073709551616.0]
);
case!(
    signed_float,
    i64,
    f64,
    [i64::MIN, -91, 1, i64::MAX],
    [-9223372036854775808.0, -91.0, 1.0, 9223372036854775808.0]
);
case!(
    word_float,
    u32,
    f64,
    [0, 1, 0x80000000, u32::MAX],
    [0.0, 1.0, 2147483648.0, 4294967295.0]
);
case!(
    byte_single,
    i8,
    f32,
    [-128, -1, 0, 127],
    [-128.0, -1.0, 0.0, 127.0]
);
case!(
    float_signed,
    f64,
    i64,
    [-9223372036854775808.0, -17.9, 0.9, 9223372036854774784.0],
    [i64::MIN, -17, 0, 9223372036854774784]
);
case!(
    float_unsigned,
    f64,
    u64,
    [-0.9, 17.9, 9223372036854775808.0, 18446744073709549568.0],
    [0, 17, 9223372036854775808, 18446744073709549568]
);
case!(
    single_unsigned,
    f32,
    u64,
    [-0.9, 17.9, 9223372036854775808.0, 18446742974197923840.0],
    [0, 17, 9223372036854775808, 18446742974197923840]
);
case!(
    single_signed,
    f32,
    i32,
    [-2147483648.0, -17.9, 0.9, 2147483520.0],
    [i32::MIN, -17, 0, 2147483520]
);
case!(
    float_byte,
    f64,
    u8,
    [-0.9, 0.9, 127.9, 255.9],
    [0, 0, 127, 255]
);
case!(
    float_half,
    f64,
    i16,
    [-32768.9, -17.9, 0.9, 32767.9],
    [i16::MIN, -17, 0, i16::MAX]
);
case!(
    float_word,
    f32,
    u32,
    [0.0, 17.9, 2147483648.0, 4294967040.0],
    [0, 17, 2147483648, 4294967040]
);
case!(
    float_widen,
    f32,
    f64,
    [-91.5, -0.0, 0.5, 16777216.0],
    [-91.5, -0.0, 0.5, 16777216.0]
);
case!(
    float_narrow,
    f64,
    f32,
    [-91.5, -0.0, 0.5, 16777217.0],
    [-91.5, -0.0, 0.5, 16777216.0]
);
case!(
    float_identity,
    f64,
    f64,
    [-91.5, -0.0, 0.5, 16777217.0],
    [-91.5, -0.0, 0.5, 16777217.0]
);

fn main() {
    signed_extend();
    signed_to_unsigned();
    unsigned_extend();
    word_extend();
    half_extend();
    signed_word_extend();
    narrow_byte();
    narrow_signed();
    narrow_half();
    narrow_word();
    same_width();
    unsigned_float();
    unsigned_single();
    signed_float();
    word_float();
    byte_single();
    float_signed();
    float_unsigned();
    single_unsigned();
    single_signed();
    float_byte();
    float_half();
    float_word();
    float_widen();
    float_narrow();
    float_identity();
    unsafe {
        puts(b"SIMD casts passed\0".as_ptr());
    }
}
