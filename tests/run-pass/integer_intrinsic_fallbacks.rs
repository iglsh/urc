#![feature(funnel_shifts, uint_carryless_mul)]

const A: u128 = 0x1234_5678_90ab_cdef_fedc_ba09_8765_4321;
const B: u128 = 0x9876_5432_10fe_dcba_abcdef01_2345_6789;
const LEFT: u128 = A.funnel_shl(B, 65);
const RIGHT: u128 = A.funnel_shr(B, 63);
const PRODUCT: u128 = A.carryless_mul(B);

fn main() {
    let a = std::hint::black_box(A);
    let b = std::hint::black_box(B);
    for shift in [0, 1, 63, 64, 65, 127] {
        let expected = if shift == 0 {
            (a, b)
        } else {
            (
                (a << shift) | (b >> (128 - shift)),
                (b >> shift) | (a << (128 - shift)),
            )
        };
        assert_eq!((a.funnel_shl(b, shift), a.funnel_shr(b, shift)), expected);
    }
    assert_eq!(a.funnel_shl(b, 65), LEFT);
    assert_eq!(a.funnel_shr(b, 63), RIGHT);
    assert_eq!(a.carryless_mul(b), PRODUCT);
    assert_eq!(a.carryless_mul(0), 0);
    assert_eq!(a.carryless_mul(1 << 127), 1 << 127);
    assert_eq!(std::hint::black_box(0xabu8).carryless_mul(3), 0xfd);
    assert_eq!(
        std::hint::black_box(0x1234u16).funnel_shr(0xabcd, 4),
        0x4abc
    );
    assert_eq!(
        std::hint::black_box(0x12345678u32).funnel_shl(0xabcdef01, 4),
        0x2345678a
    );
    assert_eq!(
        std::hint::black_box(0x1234567890abcdefu64).funnel_shr(0xfedcba9876543210, 4),
        0xffedcba987654321
    );
    println!("integer intrinsic fallbacks ok");
}
