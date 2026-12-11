unsafe extern "C" {
    fn puts(value: *const u8) -> i32;
}
const fn constant_remainder(a: f64, b: f64) -> f64 {
    a % b
}
const CONST_REM: f64 = constant_remainder(-5.5, 2.0);
const CONST_SINGLE: f32 = (5.5_f32 + 2.0 - 1.0) * 2.0 / 4.0 % 2.0;
const CONST_NEG_ZERO: f64 = -constant_remainder(4.0, 2.0);
const fn unordered(value: f64) -> bool {
    value != value
}
const CONST_NAN_NE: bool = unordered(f64::NAN);
const CONST_ORDER: bool = 1.0_f32 < 2.0 && 2.0_f64 >= 2.0;
const CONST_MAX: f64 = f64::NAN.max(7.0);
const CONST_MIN: f32 = 7.0_f32.min(-3.0);
fn main() {
    assert!(CONST_REM == -1.5);
    assert!(CONST_SINGLE == 1.25);
    assert!(CONST_NEG_ZERO.to_bits() == 0x8000000000000000);
    assert!(CONST_NAN_NE && CONST_ORDER);
    assert!(CONST_MAX == 7.0 && CONST_MIN == -3.0);
    let x = std::hint::black_box([
        -5.5_f64,
        5.5,
        f64::NAN,
        1.0,
        f64::INFINITY,
        f64::NEG_INFINITY,
        0.0,
        -0.0,
    ]);
    let y = std::hint::black_box([
        2.0_f64,
        -2.0,
        1.0,
        f64::NAN,
        f64::NEG_INFINITY,
        f64::INFINITY,
        -0.0,
        0.0,
    ]);
    let min = [
        -5.5_f64,
        -2.0,
        1.0,
        1.0,
        f64::NEG_INFINITY,
        f64::NEG_INFINITY,
        0.0,
        0.0,
    ];
    let max = [
        2.0_f64,
        5.5,
        1.0,
        1.0,
        f64::INFINITY,
        f64::INFINITY,
        0.0,
        0.0,
    ];
    let mut j = 0;
    while j < 8 {
        assert!(x[j].min(y[j]) == min[j]);
        assert!(x[j].max(y[j]) == max[j]);
        assert!((x[j] as f32).min(y[j] as f32) == min[j] as f32);
        assert!((x[j] as f32).max(y[j] as f32) == max[j] as f32);
        j += 1;
    }
    let nan = std::hint::black_box(f64::NAN);
    let both_min = nan.min(nan);
    let both_max = nan.max(nan);
    assert!(both_min != both_min && both_max != both_max);
    let nan32 = nan as f32;
    let both_min32 = nan32.min(nan32);
    let both_max32 = nan32.max(nan32);
    assert!(both_min32 != both_min32 && both_max32 != both_max32);
    let a = std::hint::black_box([5.5_f64, -5.5, 5.5, -5.5, 1.0, 0.0, -0.0]);
    let b = std::hint::black_box([2.0_f64, 2.0, -2.0, -2.0, f64::INFINITY, 2.0, 2.0]);
    let expected = [1.5_f64, -1.5, 1.5, -1.5, 1.0, 0.0, -0.0];
    let mut i = 0;
    while i < 7 {
        let result = a[i] % b[i];
        assert!(result.to_bits() == expected[i].to_bits());
        let result32 = (a[i] as f32) % (b[i] as f32);
        assert!(result32.to_bits() == (expected[i] as f32).to_bits());
        i += 1;
    }
    let dividend = std::hint::black_box([f64::INFINITY, 1.0, f64::NAN]);
    let divisor = std::hint::black_box([2.0_f64, 0.0, 2.0]);
    i = 0;
    while i < 3 {
        let result = dividend[i] % divisor[i];
        assert!(result != result);
        let result32 = (dividend[i] as f32) % (divisor[i] as f32);
        assert!(result32 != result32);
        i += 1;
    }
    unsafe {
        puts(b"float remainder passed\0".as_ptr());
    }
}
