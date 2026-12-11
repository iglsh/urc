fn main() {
    let cases = [
        (u128::MAX, u128::MAX, u128::MAX, u128::MAX),
        (1u128 << 127, 3, 7, 9),
        (0, 0, u128::MAX, u128::MAX),
        (
            0x123456789abcdef0fedcba9876543210,
            0xfedcba98765432100123456789abcdef,
            0xffffffffffffffff,
            0x11111111111111110000000000000000,
        ),
    ];
    for (a, b, c, d) in cases {
        let (lo, hi) = std::hint::black_box(a).carrying_mul_add(b, c, d);
        println!(
            "{} {} {} {}",
            lo as u64,
            (lo >> 64) as u64,
            hi as u64,
            (hi >> 64) as u64
        );
    }
    println!("max {}", std::hint::black_box(u128::MAX));
    for value in [
        0,
        1,
        1u128 << 63,
        1 << 64,
        1 << 127,
        u128::MAX,
        0x123456789abcdef0fedcba9876543210,
    ] {
        let value = std::hint::black_box(value);
        println!(
            "bits {} {} {}",
            value.leading_zeros(),
            value.trailing_zeros(),
            value.count_ones()
        );
        let value = value as i128;
        assert!(value.leading_zeros() == (value as u128).leading_zeros());
        assert!(value.trailing_zeros() == (value as u128).trailing_zeros());
        assert!(value.count_ones() == (value as u128).count_ones());
    }
}
