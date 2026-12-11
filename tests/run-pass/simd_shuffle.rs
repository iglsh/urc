#![feature(repr_simd, core_intrinsics, portable_simd)]
#![allow(internal_features)]
use core::intrinsics::simd::{
    simd_extract, simd_extract_dyn, simd_insert, simd_insert_dyn, simd_shuffle,
};
unsafe extern "C" {
    fn puts(value: *const u8) -> i32;
}
#[repr(simd)]
#[derive(Copy, Clone)]
struct I32x4([i32; 4]);
#[repr(simd)]
#[derive(Copy, Clone)]
struct U32x4([u32; 4]);
#[repr(simd)]
#[derive(Copy, Clone)]
struct I8x8([i8; 8]);
#[repr(simd)]
#[derive(Copy, Clone)]
struct I8x4([i8; 4]);
#[repr(simd)]
#[derive(Copy, Clone)]
struct F64x2([f64; 2]);
#[repr(simd)]
#[derive(Copy, Clone)]
struct F64x4([f64; 4]);

const NAMED: U32x4 = U32x4([7, 1, 0, 4]);
fn lane<const N: i32>(value: I32x4) -> i32 {
    unsafe { simd_extract(value, const { N as u32 }) }
}
const fn reverse_indices<const N: usize>() -> [u32; N] {
    let mut result = [0; N];
    let mut i = 0;
    while i < N {
        result[i] = (N - i - 1) as u32;
        i += 1;
    }
    result
}
fn main() {
    unsafe {
        let first = I32x4([-1, 2, -3, 4]);
        let second = I32x4([5, -6, 7, -8]);
        assert!(lane::<2>(first) == -3 && simd_extract::<_, i32>(first, 0) == -1);
        let inserted = simd_insert(first, const { 2 }, -91i32);
        assert!(
            simd_extract::<_, i32>(inserted, 2) == -91 && simd_extract::<_, i32>(inserted, 1) == 2
        );
        let dynamic_index = std::hint::black_box(1u32);
        let dynamic = simd_insert_dyn(I8x8([1, 2, 3, 4, 5, 6, 7, 8]), dynamic_index, -128i8);
        assert!(
            simd_extract_dyn::<_, i8>(dynamic, dynamic_index) == -128
                && simd_extract::<_, i8>(dynamic, 7) == 8
        );
        let float_dynamic = simd_insert_dyn(F64x2([1.25, 2.5]), dynamic_index, -0.0f64);
        assert!(simd_extract_dyn::<_, f64>(float_dynamic, 0) == 1.25);
        let float_bits: [u64; 2] = core::mem::transmute(float_dynamic);
        assert!(float_bits[1] == 0x8000000000000000);
        let selected: [i32; 4] =
            core::mem::transmute::<I32x4, _>(simd_shuffle(first, second, NAMED));
        assert!(selected[0] == -8 && selected[1] == 2 && selected[2] == -1 && selected[3] == 5);
        let reversed: [i32; 4] = core::mem::transmute::<I32x4, _>(simd_shuffle(
            first,
            second,
            const { U32x4(reverse_indices::<4>()) },
        ));
        assert!(reversed[0] == 4 && reversed[3] == -1);
        let repeated: [i32; 4] = core::mem::transmute::<I32x4, _>(simd_shuffle(
            first,
            second,
            const { U32x4([3, 3, 0, 0]) },
        ));
        assert!(repeated[0] == 4 && repeated[1] == 4 && repeated[3] == -1);
        let narrow: [i8; 4] = core::mem::transmute::<I8x4, _>(simd_shuffle(
            I8x8([0, 1, 2, 3, 4, 5, 6, 7]),
            I8x8([8, 9, 10, 11, 12, 13, 14, 15]),
            const { U32x4([6, 7, 8, 9]) },
        ));
        assert!(narrow[0] == 6 && narrow[1] == 7 && narrow[2] == 8 && narrow[3] == 9);
        let floats: [f64; 4] = core::mem::transmute::<F64x4, _>(simd_shuffle(
            F64x2([-1.25, 2.5]),
            F64x2([3.75, -4.0]),
            const { U32x4([3, 0, 2, 1]) },
        ));
        assert!(floats[0] == -4.0 && floats[1] == -1.25 && floats[2] == 3.75 && floats[3] == 2.5);
    }
    let original = core::simd::Simd::<u8, 16>::from_array([
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
    ]);
    let reversed = original.reverse().to_array();
    assert!(reversed[0] == 15 && reversed[7] == 8 && reversed[15] == 0);
    unsafe {
        puts(b"SIMD shuffle passed\0".as_ptr());
    }
}
