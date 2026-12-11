unsafe extern "C" {
    fn printf(fmt: *const u8, ...) -> i32;
}
#[inline(never)]
fn bits(value: u64) -> (u32, u32) {
    (value.count_ones(), value.trailing_zeros())
}
#[inline(never)]
fn mul(a: i64, b: i64) -> (i64, bool) {
    a.overflowing_mul(b)
}
fn main() {
    for value in [0u64, 1, 240, u64::MAX] {
        let (ones, zeros) = bits(value);
        unsafe {
            printf("%u %u\n\0" as *const str as *const u8, ones, zeros);
        }
    }
    for (a, b) in [(2i64, 3i64), (-2, 3), (i64::MAX, 2), (i64::MIN, -1)] {
        let (value, overflow) = mul(a, b);
        unsafe {
            printf(
                "%lld %u\n\0" as *const str as *const u8,
                value,
                overflow as u32,
            );
        }
    }
    let neg = -1i64 as i128;
    let wide = u64::MAX as u128;
    unsafe {
        printf(
            "%u %u %u\n\0" as *const str as *const u8,
            (neg < 0) as u32,
            (wide > 1) as u32,
            (wide == u64::MAX as u128) as u32,
        );
    }
}
