#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "crc")]
unsafe fn check() {
    let seed = 0xff00_ff00;
    let byte = std::hint::black_box(0x63u8);
    let word = std::hint::black_box(0x1234_5678u32);
    let wide = std::hint::black_box(0xfeed_abcd_1234_5678u64);
    let mut first = seed;
    let mut second = seed;
    let mut third = seed;
    unsafe {
        core::arch::asm!(
            "crc32b {sum:w}, {sum:w}, {value:w}",
            sum = inout(reg) first,
            value = in(reg) byte,
            options(pure, nomem, nostack, preserves_flags),
        );
        core::arch::asm!(
            "crc32cw {sum:w}, {sum:w}, {value:w}",
            sum = inout(reg) second,
            value = in(reg) word,
            options(nostack, nomem, pure, preserves_flags),
        );
        core::arch::asm!(
            "crc32x {sum:w}, {sum:w}, {value:x}",
            sum = inout(reg) third,
            value = in(reg) wide,
            options(pure, nomem, nostack, preserves_flags),
        );
        assert_eq!(first, core::arch::aarch64::__crc32b(seed, byte));
        assert_eq!(second, core::arch::aarch64::__crc32cw(seed, word));
        assert_eq!(third, core::arch::aarch64::__crc32d(seed, wide));
    }
}

fn main() {
    #[cfg(target_arch = "aarch64")]
    if std::arch::is_aarch64_feature_detected!("crc") {
        unsafe { check() }
    }
}
