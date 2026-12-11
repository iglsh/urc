unsafe extern "C" {
    fn printf(format: *const u8, ...) -> i32;
}

fn next(seed: &mut u64) -> u128 {
    *seed = seed
        .wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407);
    let low = *seed;
    *seed = seed
        .wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407);
    ((*seed as u128) << 64) | low as u128
}
fn mix(hash: &mut u64, value: u128, flag: bool) {
    *hash = hash
        .wrapping_mul(6364136223846793005)
        .wrapping_add(value as u64);
    *hash = hash
        .wrapping_mul(6364136223846793005)
        .wrapping_add((value >> 64) as u64);
    *hash = hash
        .wrapping_mul(6364136223846793005)
        .wrapping_add(flag as u64);
}
fn shifts(hash: &mut u64, a: u128, count: u32) {
    let (value, overflow) = a.overflowing_shl(count);
    mix(hash, value, overflow);
    let (value, overflow) = a.overflowing_shr(count);
    mix(hash, value, overflow);
    let (value, overflow) = (a as i128).overflowing_shr(count);
    mix(hash, value as u128, overflow);
}
fn main() {
    let mut seed = 17u64;
    let mut hash = 0u64;
    let mut i = 0;
    while i < 32 {
        let a = next(&mut seed);
        let b = next(&mut seed) | 1;
        let (value, flag) = a.overflowing_add(b);
        mix(&mut hash, value, flag);
        let (value, flag) = a.overflowing_sub(b);
        mix(&mut hash, value, flag);
        let (value, flag) = a.overflowing_mul(b);
        mix(&mut hash, value, flag);
        let sa = a as i128;
        let sb = b as i128;
        let (value, flag) = sa.overflowing_add(sb);
        mix(&mut hash, value as u128, flag);
        let (value, flag) = sa.overflowing_sub(sb);
        mix(&mut hash, value as u128, flag);
        let (value, flag) = sa.overflowing_mul(sb);
        mix(&mut hash, value as u128, flag);
        mix(&mut hash, a * b, false);
        mix(&mut hash, a / b, false);
        mix(&mut hash, a % b, false);
        mix(&mut hash, (sa / sb) as u128, false);
        mix(&mut hash, (sa % sb) as u128, false);
        mix(&mut hash, (!a & b) | (a ^ b), false);
        mix(&mut hash, (-sa) as u128, false);
        shifts(&mut hash, a, (i * 37) as u32);
        i += 1;
    }
    shifts(&mut hash, 0x123456789abcdef0_fedcba9876543210, 0);
    shifts(&mut hash, 0x123456789abcdef0_fedcba9876543210, 1);
    shifts(&mut hash, 0x123456789abcdef0_fedcba9876543210, 63);
    shifts(&mut hash, 0x123456789abcdef0_fedcba9876543210, 64);
    shifts(&mut hash, 0x123456789abcdef0_fedcba9876543210, 65);
    shifts(&mut hash, 0x123456789abcdef0_fedcba9876543210, 127);
    shifts(&mut hash, 0x123456789abcdef0_fedcba9876543210, 128);
    shifts(&mut hash, 0x123456789abcdef0_fedcba9876543210, 255);
    assert!(u128::MAX.overflowing_add(1) == (0, true));
    assert!(0u128.overflowing_sub(1) == (u128::MAX, true));
    assert!(u128::MAX.overflowing_mul(u128::MAX) == (1, true));
    assert!((u64::MAX as u128).overflowing_add(1) == (1u128 << 64, false));
    assert!((1u128 << 64).overflowing_sub(1) == (u64::MAX as u128, false));
    assert!(
        (u64::MAX as u128).overflowing_mul(u64::MAX as u128)
            == (340282366920938463426481119284349108225, false)
    );
    assert!(i128::MAX.overflowing_add(1) == (i128::MIN, true));
    assert!(i128::MIN.overflowing_sub(1) == (i128::MAX, true));
    assert!(i128::MIN.overflowing_mul(-1) == (i128::MIN, true));
    assert!(i128::MIN.overflowing_mul(1) == (i128::MIN, false));
    assert!(i128::MIN.overflowing_mul(0) == (0, false));
    assert!((-1i128).overflowing_mul(-1) == (1, false));
    assert!(i128::MAX.overflowing_mul(2) == (-2, true));
    assert!((-(1i128 << 100)).overflowing_mul(1i128 << 20) == (-(1i128 << 120), false));
    assert!(i128::MIN.cmp(&i128::MAX) as i8 == -1);
    assert!(u128::MAX.cmp(&1) as i8 == 1);
    assert!(1u128.cmp(&1) as i8 == 0);
    assert!(((1u128 << 100) | 1).cmp(&((1u128 << 100) | 2)) as i8 == -1);
    assert!((-1i128).cmp(&-2) as i8 == 1);
    assert!(
        core::time::Duration::from_secs(u64::MAX).as_nanos() == (u64::MAX as u128) * 1_000_000_000
    );
    unsafe {
        printf("%llu\n\0" as *const str as *const u8, hash);
    }
}
