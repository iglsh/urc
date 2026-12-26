// The SHA-1 instructions, whose second operand can be a single word.
#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "sha2")]
unsafe fn check() {
    use std::arch::aarch64::*;
    let a = vdupq_n_u32(0x01234567);
    let b = vld1q_u32([1u32, 2, 3, 4].as_ptr());
    let all = [
        vsha1cq_u32(a, 7, b),
        vsha1mq_u32(a, 7, b),
        vsha1pq_u32(a, 7, b),
        vsha1su0q_u32(a, b, a),
        vsha1su1q_u32(a, b),
    ];
    let expected: [[u32; 4]; 5] = [
        [0x3576b652, 0x15a62899, 0xaca87423, 0xc962fc93],
        [0xc25f5115, 0x3a06ad59, 0x2cf1352d, 0xc962fc93],
        [0xbb72afb9, 0x83fb4c87, 0x9cba9829, 0xc962fc93],
        [0x1234567, 0x1234567, 0x1, 0x2],
        [0x2468aca, 0x2468ac8, 0x2468ac6, 0x6cb9f5a],
    ];
    for (value, expected) in all.into_iter().zip(expected) {
        let mut words = [0u32; 4];
        vst1q_u32(words.as_mut_ptr(), value);
        assert_eq!(words, expected);
    }
    assert_eq!(vsha1h_u32(0x89abcdef), 0xe26af37b);
}

fn main() {
    #[cfg(target_arch = "aarch64")]
    unsafe {
        check();
    }
}
