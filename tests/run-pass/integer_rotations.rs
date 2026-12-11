unsafe extern "C" {
    fn puts(value: *const u8) -> i32;
}
fn main() {
    let counts = std::hint::black_box([
        0_u32,
        1,
        7,
        8,
        15,
        16,
        31,
        32,
        63,
        64,
        65,
        127,
        128,
        129,
        255,
        u32::MAX,
    ]);
    {
        let value = std::hint::black_box(0x10_u8);
        let left: [u8; 16] = [
            0x10, 0x20, 0x8, 0x10, 0x8, 0x10, 0x8, 0x10, 0x8, 0x10, 0x20, 0x8, 0x10, 0x20, 0x8, 0x8,
        ];
        let right: [u8; 16] = [
            0x10, 0x8, 0x20, 0x10, 0x20, 0x10, 0x20, 0x10, 0x20, 0x10, 0x8, 0x20, 0x10, 0x8, 0x20,
            0x20,
        ];
        let mut i = 0;
        while i < 16 {
            assert!(value.rotate_left(counts[i]) == left[i]);
            assert!(value.rotate_right(counts[i]) == right[i]);
            assert!((value as i8).rotate_left(counts[i]) == left[i] as i8);
            assert!((value as i8).rotate_right(counts[i]) == right[i] as i8);
            i += 1;
        }
        const CONST_LEFT: u8 = 0x10_u8.rotate_left(7);
        const CONST_RIGHT: i8 = (0x10_u8 as i8).rotate_right(7);
        assert!(CONST_LEFT == 0x8);
        assert!(CONST_RIGHT == 0x20_u8 as i8);
    }
    {
        let value = std::hint::black_box(0x3210_u16);
        let left: [u16; 16] = [
            0x3210, 0x6420, 0x819, 0x1032, 0x1908, 0x3210, 0x1908, 0x3210, 0x1908, 0x3210, 0x6420,
            0x1908, 0x3210, 0x6420, 0x1908, 0x1908,
        ];
        let right: [u16; 16] = [
            0x3210, 0x1908, 0x2064, 0x1032, 0x6420, 0x3210, 0x6420, 0x3210, 0x6420, 0x3210, 0x1908,
            0x6420, 0x3210, 0x1908, 0x6420, 0x6420,
        ];
        let mut i = 0;
        while i < 16 {
            assert!(value.rotate_left(counts[i]) == left[i]);
            assert!(value.rotate_right(counts[i]) == right[i]);
            assert!((value as i16).rotate_left(counts[i]) == left[i] as i16);
            assert!((value as i16).rotate_right(counts[i]) == right[i] as i16);
            i += 1;
        }
        const CONST_LEFT: u16 = 0x3210_u16.rotate_left(7);
        const CONST_RIGHT: i16 = (0x3210_u16 as i16).rotate_right(7);
        assert!(CONST_LEFT == 0x819);
        assert!(CONST_RIGHT == 0x2064_u16 as i16);
    }
    {
        let value = std::hint::black_box(0x76543210_u32);
        let left: [u32; 16] = [
            0x76543210, 0xeca86420, 0x2a19083b, 0x54321076, 0x19083b2a, 0x32107654, 0x3b2a1908,
            0x76543210, 0x3b2a1908, 0x76543210, 0xeca86420, 0x3b2a1908, 0x76543210, 0xeca86420,
            0x3b2a1908, 0x3b2a1908,
        ];
        let right: [u32; 16] = [
            0x76543210, 0x3b2a1908, 0x20eca864, 0x10765432, 0x6420eca8, 0x32107654, 0xeca86420,
            0x76543210, 0xeca86420, 0x76543210, 0x3b2a1908, 0xeca86420, 0x76543210, 0x3b2a1908,
            0xeca86420, 0xeca86420,
        ];
        let mut i = 0;
        while i < 16 {
            assert!(value.rotate_left(counts[i]) == left[i]);
            assert!(value.rotate_right(counts[i]) == right[i]);
            assert!((value as i32).rotate_left(counts[i]) == left[i] as i32);
            assert!((value as i32).rotate_right(counts[i]) == right[i] as i32);
            i += 1;
        }
        const CONST_LEFT: u32 = 0x76543210_u32.rotate_left(7);
        const CONST_RIGHT: i32 = (0x76543210_u32 as i32).rotate_right(7);
        assert!(CONST_LEFT == 0x2a19083b);
        assert!(CONST_RIGHT == 0x20eca864_u32 as i32);
    }
    {
        let value = std::hint::black_box(0xfedcba9876543210_u64);
        let left: [u64; 16] = [
            0xfedcba9876543210,
            0xfdb97530eca86421,
            0x6e5d4c3b2a19087f,
            0xdcba9876543210fe,
            0x5d4c3b2a19087f6e,
            0xba9876543210fedc,
            0x3b2a19087f6e5d4c,
            0x76543210fedcba98,
            0x7f6e5d4c3b2a1908,
            0xfedcba9876543210,
            0xfdb97530eca86421,
            0x7f6e5d4c3b2a1908,
            0xfedcba9876543210,
            0xfdb97530eca86421,
            0x7f6e5d4c3b2a1908,
            0x7f6e5d4c3b2a1908,
        ];
        let right: [u64; 16] = [
            0xfedcba9876543210,
            0x7f6e5d4c3b2a1908,
            0x21fdb97530eca864,
            0x10fedcba98765432,
            0x6421fdb97530eca8,
            0x3210fedcba987654,
            0xeca86421fdb97530,
            0x76543210fedcba98,
            0xfdb97530eca86421,
            0xfedcba9876543210,
            0x7f6e5d4c3b2a1908,
            0xfdb97530eca86421,
            0xfedcba9876543210,
            0x7f6e5d4c3b2a1908,
            0xfdb97530eca86421,
            0xfdb97530eca86421,
        ];
        let mut i = 0;
        while i < 16 {
            assert!(value.rotate_left(counts[i]) == left[i]);
            assert!(value.rotate_right(counts[i]) == right[i]);
            assert!((value as i64).rotate_left(counts[i]) == left[i] as i64);
            assert!((value as i64).rotate_right(counts[i]) == right[i] as i64);
            i += 1;
        }
        const CONST_LEFT: u64 = 0xfedcba9876543210_u64.rotate_left(7);
        const CONST_RIGHT: i64 = (0xfedcba9876543210_u64 as i64).rotate_right(7);
        assert!(CONST_LEFT == 0x6e5d4c3b2a19087f);
        assert!(CONST_RIGHT == 0x21fdb97530eca864_u64 as i64);
    }
    {
        let value = std::hint::black_box(0x89abcdef01234567fedcba9876543210_u128);
        let left: [u128; 16] = [
            0x89abcdef01234567fedcba9876543210,
            0x13579bde02468acffdb97530eca86421,
            0xd5e6f78091a2b3ff6e5d4c3b2a190844,
            0xabcdef01234567fedcba987654321089,
            0xe6f78091a2b3ff6e5d4c3b2a190844d5,
            0xcdef01234567fedcba987654321089ab,
            0x8091a2b3ff6e5d4c3b2a190844d5e6f7,
            0x1234567fedcba987654321089abcdef,
            0xff6e5d4c3b2a190844d5e6f78091a2b3,
            0xfedcba987654321089abcdef01234567,
            0xfdb97530eca8642113579bde02468acf,
            0x44d5e6f78091a2b3ff6e5d4c3b2a1908,
            0x89abcdef01234567fedcba9876543210,
            0x13579bde02468acffdb97530eca86421,
            0x44d5e6f78091a2b3ff6e5d4c3b2a1908,
            0x44d5e6f78091a2b3ff6e5d4c3b2a1908,
        ];
        let right: [u128; 16] = [
            0x89abcdef01234567fedcba9876543210,
            0x44d5e6f78091a2b3ff6e5d4c3b2a1908,
            0x2113579bde02468acffdb97530eca864,
            0x1089abcdef01234567fedcba98765432,
            0x642113579bde02468acffdb97530eca8,
            0x321089abcdef01234567fedcba987654,
            0xeca8642113579bde02468acffdb97530,
            0x7654321089abcdef01234567fedcba98,
            0xfdb97530eca8642113579bde02468acf,
            0xfedcba987654321089abcdef01234567,
            0xff6e5d4c3b2a190844d5e6f78091a2b3,
            0x13579bde02468acffdb97530eca86421,
            0x89abcdef01234567fedcba9876543210,
            0x44d5e6f78091a2b3ff6e5d4c3b2a1908,
            0x13579bde02468acffdb97530eca86421,
            0x13579bde02468acffdb97530eca86421,
        ];
        let mut i = 0;
        while i < 16 {
            assert!(value.rotate_left(counts[i]) == left[i]);
            assert!(value.rotate_right(counts[i]) == right[i]);
            assert!((value as i128).rotate_left(counts[i]) == left[i] as i128);
            assert!((value as i128).rotate_right(counts[i]) == right[i] as i128);
            i += 1;
        }
        const CONST_LEFT: u128 = 0x89abcdef01234567fedcba9876543210_u128.rotate_left(7);
        const CONST_RIGHT: i128 = (0x89abcdef01234567fedcba9876543210_u128 as i128).rotate_right(7);
        assert!(CONST_LEFT == 0xd5e6f78091a2b3ff6e5d4c3b2a190844);
        assert!(CONST_RIGHT == 0x2113579bde02468acffdb97530eca864_u128 as i128);
    }
    unsafe {
        puts(b"integer rotations passed\0".as_ptr());
    }
}
