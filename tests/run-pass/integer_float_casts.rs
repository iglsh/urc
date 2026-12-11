unsafe extern "C" {
    fn puts(value: *const u8) -> i32;
}
const DOUBLE: f64 = u64::MAX as f64;
const SINGLE: f32 = u128::MAX as f32;
const SIGNED: f64 = i128::MIN as f64;
const WIDEN: f64 = -17.5_f32 as f64;
const NARROW: f32 = 16777217.0_f64 as f32;
const NAN_INTEGER: u64 = f64::NAN as u64;
const POSITIVE_LIMIT: u128 = f64::INFINITY as u128;
const NEGATIVE_LIMIT: i128 = f32::NEG_INFINITY as i128;
const TRUNCATED: i16 = -17.9_f64 as i16;
const SATURATED: u8 = 300.0_f32 as u8;
fn main() {
    for value in [
        f64::NAN,
        f64::INFINITY,
        f64::NEG_INFINITY,
        0.0,
        -17.9,
        300.0,
        2_f64.powi(63),
        2_f64.powi(64),
        2_f64.powi(100),
        -2_f64.powi(100),
        2_f64.powi(127),
        2_f64.powi(128),
    ] {
        let value = std::hint::black_box(value);
        println!(
            "{} {} {} {} {} {}",
            value as i128, value as u128, value as i64, value as u64, value as i8, value as u8
        );
        let value = std::hint::black_box(value as f32);
        println!(
            "{} {} {} {} {} {}",
            value as i128, value as u128, value as i64, value as u64, value as i8, value as u8
        );
    }
    assert!(DOUBLE == 18446744073709551616.0);
    assert!(SINGLE.to_bits() == 0x7f800000);
    assert!(SIGNED == -170141183460469231731687303715884105728.0);
    assert!(WIDEN == -17.5 && NARROW == 16777216.0);
    assert!(NAN_INTEGER == 0 && POSITIVE_LIMIT == u128::MAX && NEGATIVE_LIMIT == i128::MIN);
    assert!(TRUNCATED == -17 && SATURATED == 255);
    let unsigned = u64::MAX;
    assert!(unsigned as f64 == 18446744073709551616.0);
    assert!(unsigned as f32 == 18446744073709551616.0f32);
    let wide = (1u128 << 100) + 123456789;
    assert!(wide as f64 == 1267650600228229401496703205376.0);
    assert!(wide as f32 == 1267650600228229401496703205376.0f32);
    let signed = -(1i128 << 100);
    assert!(signed as f64 == -1267650600228229401496703205376.0);
    assert!(signed as f32 == -1267650600228229401496703205376.0f32);
    assert!((u128::MAX as f32).to_bits() == 0x7f80_0000);
    assert!(u32::MAX as f64 == 4294967295.0);
    assert!((-17i64) as f64 == -17.0);
    unsafe {
        puts(b"integer float casts passed\0".as_ptr());
    }
}
