unsafe extern "C" {
    fn puts(value: *const u8) -> i32;
}
#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "crc,neon")]
unsafe fn check() {
    use core::arch::aarch64::*;
    fn crc(mut crc: u32, mut data: u64, bytes: u32, poly: u32) -> u32 {
        for _ in 0..bytes {
            crc ^= data as u8 as u32;
            for _ in 0..8 {
                crc = (crc >> 1) ^ if crc & 1 != 0 { poly } else { 0 };
            }
            data >>= 8;
        }
        crc
    }
    let mut state = 0x12345678u32;
    for _ in 0..32 {
        state = state.wrapping_mul(1664525).wrapping_add(1013904223);
        let value = std::hint::black_box(((state as u64) << 32) | (!state as u64));
        assert!(__crc32b(state, value as u8) == crc(state, value, 1, 0xedb88320));
        assert!(__crc32h(state, value as u16) == crc(state, value, 2, 0xedb88320));
        assert!(__crc32w(state, value as u32) == crc(state, value, 4, 0xedb88320));
        assert!(__crc32d(state, value) == crc(state, value, 8, 0xedb88320));
        assert!(__crc32cb(state, value as u8) == crc(state, value, 1, 0x82f63b78));
        assert!(__crc32ch(state, value as u16) == crc(state, value, 2, 0x82f63b78));
        assert!(__crc32cw(state, value as u32) == crc(state, value, 4, 0x82f63b78));
        assert!(__crc32cd(state, value) == crc(state, value, 8, 0x82f63b78));
    }
    let table: [u8; 16] = [31, 29, 23, 19, 17, 13, 11, 7, 5, 3, 2, 1, 41, 43, 47, 53];
    for base in [0u8, 8, 16, 128, 240] {
        let mut indices = [0u8; 16];
        for i in 0..16 {
            indices[i] = base.wrapping_add(i as u8);
        }
        let actual: [u8; 16] = unsafe {
            core::mem::transmute(vqtbl1q_u8(
                core::mem::transmute(table),
                core::mem::transmute(indices),
            ))
        };
        for i in 0..16 {
            assert!(
                actual[i]
                    == if indices[i] < 16 {
                        table[indices[i] as usize]
                    } else {
                        0
                    }
            );
        }
    }
}
fn main() {
    #[cfg(target_arch = "aarch64")]
    unsafe {
        check();
    }
    unsafe {
        puts(b"crc and table lookup passed\0".as_ptr());
    }
}
