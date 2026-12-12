unsafe extern "C" {
    fn puts(value: *const u8) -> i32;
}
macro_rules! check_math {
    ($ty:ty) => {{
        let two: $ty = std::hint::black_box(2.0);
        let negative: $ty = std::hint::black_box(-3.75);
        assert_eq!(negative.div_euclid(two), -2.0);
        assert_eq!(negative.div_euclid(-two), 2.0);
        assert_eq!(negative.rem_euclid(two), 0.25);
        assert_eq!(negative.rem_euclid(-two), 0.25);
        assert!((two * 72.0).sqrt() == 12.0);
        assert!(((-two * 4.0).cbrt() + two).abs() < 0.000001);
        assert!(std::hint::black_box(-0.0 as $ty).cbrt().to_bits() == (-0.0 as $ty).to_bits());
        assert!(two.powf(3.0) == 8.0);
        assert!(two.powi(-3) == 0.125);
        assert!(two.powi(0) == 1.0);
        assert!((-two).powi(5) == -32.0);
        assert!(std::hint::black_box(1.0 as $ty).powi(i32::MIN) == 1.0);
        assert!(negative.abs() == 3.75);
        assert!(negative.copysign(two) == 3.75);
        assert!(two.copysign(negative) == -2.0);
        assert!(two.copysign(std::hint::black_box(-0.0 as $ty)) == -2.0);
        assert!(negative.floor() == -4.0);
        assert!(negative.ceil() == -3.0);
        assert!(negative.round() == -4.0);
        assert!(negative.trunc() == -3.0);
        assert!(negative.fract() == -0.75);
        assert!(std::hint::black_box(2.5 as $ty).round() == 3.0);
        assert!(std::hint::black_box(-2.5 as $ty).round() == -3.0);
        assert_eq!(std::hint::black_box(-2.5 as $ty).round_ties_even(), -2.0);
        assert_eq!(std::hint::black_box(3.5 as $ty).round_ties_even(), 4.0);
        assert_eq!(
            std::hint::black_box(-0.5 as $ty)
                .round_ties_even()
                .to_bits(),
            (-0.0 as $ty).to_bits()
        );
        assert_eq!(std::hint::black_box(0.75 as $ty).round_ties_even(), 1.0);
        assert_eq!(std::hint::black_box(1.5 as $ty).round_ties_even(), 2.0);
        assert_eq!(std::hint::black_box(1.75 as $ty).round_ties_even(), 2.0);
        let large = 2.0 / <$ty>::EPSILON;
        assert_eq!(std::hint::black_box(large).round_ties_even(), large);
        assert_eq!(
            std::hint::black_box(<$ty>::INFINITY).round_ties_even(),
            <$ty>::INFINITY
        );
        assert!(std::hint::black_box(<$ty>::NAN).round_ties_even().is_nan());
        let epsilon = <$ty>::EPSILON;
        let factor = std::hint::black_box(1.0 + epsilon);
        assert_eq!(factor.mul_add(1.0 - epsilon, -1.0), -epsilon * epsilon);
        assert!(two.log2() == 1.0);
        assert!((two.powi(4).log(two) - 4.0).abs() < 0.000001);
        assert!((two.powi(8).log(16.0) - 2.0).abs() < 0.000001);
        assert!(negative.log(two).is_nan());
        assert!(two.log(-two).is_nan());
        assert!((two * 5.0).log10() == 1.0);
        let one = two / 2.0;
        assert!((one.exp() - 2.718281828459045).abs() < 0.000001);
        assert!((one.exp().ln() - one).abs() < 0.000001);
        assert!((one.sin() - 0.8414709848078965).abs() < 0.000001);
        assert!((one.cos() - 0.5403023058681398).abs() < 0.000001);
        assert!((one.tan() - 1.5574077246549023).abs() < 0.000001);
        assert!(negative.sqrt().is_nan());
        assert!(std::hint::black_box(<$ty>::INFINITY).sqrt() == <$ty>::INFINITY);
        assert!(std::hint::black_box(-0.0 as $ty).sqrt().to_bits() == (-0.0 as $ty).to_bits());
        assert!(std::hint::black_box(-0.0 as $ty).abs().to_bits() == (0.0 as $ty).to_bits());
    }};
}
fn main() {
    check_math!(f32);
    check_math!(f64);
    const ABS: f64 = (-3.5_f64).abs();
    assert!(ABS == 3.5);
    let nan64 = std::hint::black_box(f64::from_bits(0xfff8000000001234));
    assert!(nan64.abs().to_bits() == 0x7ff8000000001234);
    assert!(nan64.copysign(1.0).to_bits() == 0x7ff8000000001234);
    let nan32 = std::hint::black_box(f32::from_bits(0xffc01234));
    assert!(nan32.abs().to_bits() == 0x7fc01234);
    assert!(nan32.copysign(1.0).to_bits() == 0x7fc01234);
    unsafe {
        puts(b"float math passed\0".as_ptr());
    }
}
