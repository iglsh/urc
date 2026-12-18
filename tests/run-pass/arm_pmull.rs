#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
#[target_feature(enable = "aes")]
unsafe fn check() {
    let a = std::hint::black_box(0x8123_4567_89ab_cdefu64);
    let b = std::hint::black_box(0xfedc_ba98_7654_3210u64);
    let mut expected = 0u128;
    for bit in 0..64 {
        if (b >> bit) & 1 != 0 {
            expected ^= (a as u128) << bit;
        }
    }
    assert_eq!(core::arch::aarch64::vmull_p64(a, b), expected);
}

fn main() {
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    unsafe {
        check()
    }
}
