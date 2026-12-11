#![allow(invalid_nan_comparisons)]

struct Values {
    single: f32,
    double: f64,
}
fn values() -> &'static Values {
    &Values {
        single: -0.0f32,
        double: 1.25f64 + 2.5f64,
    }
}
fn array() -> &'static [f32] {
    &[1.25f32, -0.0f32, 2.0f32 * 3.0f32, 5.5f32 % 2.0f32]
}
#[inline(never)]
fn clobber() {
    let buffer = std::hint::black_box([0x5555555555555555u64; 128]);
    std::hint::black_box(buffer);
}
fn main() {
    assert_eq!(8.5f64, 8.5f64);
    assert_eq!(1.25f32, 1.25f32);
    assert_eq!(-8.5f64, -8.5f64);
    assert_eq!(1.25f32 + 2.5f32, 3.75f32);
    let values = values();
    let table = array();
    clobber();
    assert_eq!(values.single.to_bits(), 0x80000000);
    assert_eq!(values.double, 3.75);
    assert_eq!(table[0], 1.25f32);
    assert_eq!(table[1].to_bits(), 0x80000000);
    assert_eq!(table[2], 6.0f32);
    assert_eq!(table[3], 1.5f32);
    let sub: &'static f64 = &(7.0f64 - 2.5f64);
    assert_eq!(*sub, 4.5f64);
    let quotient: &'static f32 = &(5.0f32 / 2.0f32);
    assert_eq!(*quotient, 2.5f32);
    let division: &'static f64 = &(1.0f64 / 0.0f64);
    assert_eq!(division.to_bits(), 0x7ff0000000000000);
    let nan: &'static f64 = &(0.0f64 / 0.0f64);
    assert!(nan.is_nan());
    let equal: &'static bool = &(f64::NAN == f64::NAN);
    let unequal: &'static bool = &(f64::NAN != f64::NAN);
    let ordered: &'static bool = &(f64::NAN < 1.0f64);
    assert!(!*equal && *unequal && !*ordered);
    let flags: &'static [bool] = &[f64::NAN <= 1.0f64, f64::NAN > 1.0f64, f64::NAN >= 1.0f64];
    assert!(!flags[0] && !flags[1] && !flags[2]);
    let zero_equal: &'static bool = &(0.0f32 == -0.0f32);
    assert!(*zero_equal);

    let rounded: &'static f32 = &1.0000000596046447753906250000000000000000000000000001f32;
    assert_eq!(rounded.to_bits(), 0x3f800001);
    // An explicit f64-to-f32 cast must still perform the two requested rounds.
    let cast: &'static f32 = &(1.0000000596046447753906250000000000000000000000000001f64 as f32);
    assert_eq!(cast.to_bits(), 0x3f800000);
    let widened: &'static f64 = &(1.25f32 as f64);
    assert_eq!(*widened, 1.25f64);
    let truncated: &'static i32 = &(-3.75f64 as i32);
    assert_eq!(*truncated, -3);
    let saturated: &'static u8 = &(f64::INFINITY as u8);
    assert_eq!(*saturated, 255);
    let from_nan: &'static u32 = &(f64::NAN as u32);
    assert_eq!(*from_nan, 0);
    let integer: &'static f32 = &(16777217u32 as f32);
    assert_eq!(integer.to_bits(), 0x4b800000);
    const NEGATIVE: f64 = -0.0;
    const ROUNDED: f32 = 1.0000000596046447753906250000000000000000000000000001f32;
    assert_eq!(NEGATIVE.to_bits(), 0x8000000000000000);
    assert_eq!(ROUNDED.to_bits(), 0x3f800001);
    const INTEGER_SPELLING: f32 = 9223372586610589697f32;
    assert_eq!(INTEGER_SPELLING.to_bits(), 0x5f000001);
    const NARROW: i8 = -3.75f32 as i8;
    const NARROW_EQUAL: bool = NARROW == -3;
    assert!(NARROW_EQUAL);
    const INFERRED_SINGLE: f32 = 1.0000000596046447753906250000000000000000000000000001 as f32;
    assert_eq!(INFERRED_SINGLE.to_bits(), 0x3f800001);
    let binary = (1.0000000596046447753906250000000000000000000000000001 + 0.0) as f32;
    let block = { 1.0000000596046447753906250000000000000000000000000001 } as f32;
    let branch = (if std::hint::black_box(true) {
        1.0000000596046447753906250000000000000000000000000001
    } else {
        0.0
    }) as f32;
    fn id<T>(value: T) -> T {
        value
    }
    let generic = id(1.0000000596046447753906250000000000000000000000000001) as f32;
    assert_eq!(binary.to_bits(), 0x3f800000);
    assert_eq!(block.to_bits(), 0x3f800001);
    assert_eq!(branch.to_bits(), 0x3f800000);
    assert_eq!(generic.to_bits(), 0x3f800000);
    let inferred_equal: &'static bool =
        &(1.0000000596046447753906250000000000000000000000000001 == ROUNDED);
    assert!(*inferred_equal);
    let table: [u8; 3f32 as usize] = [1; 3];
    assert_eq!(table.len(), 3);
    println!("promoted floats ok");
}
