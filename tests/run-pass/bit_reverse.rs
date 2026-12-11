unsafe extern "C" {
    fn puts(value: *const u8) -> i32;
}

fn main() {
    const SWAPPED: u128 = 0x0123456789abcdef_fedcba9876543210u128.swap_bytes();
    const REVERSED: u16 = 0x1234u16.reverse_bits();
    assert!(SWAPPED == 0x1032547698badcfe_efcdab8967452301);
    assert!(REVERSED == 0x2c48);
    assert!(std::hint::black_box(0x12u8).swap_bytes() == 0x12);
    assert!(std::hint::black_box(0x1234u16).swap_bytes() == 0x3412);
    assert!(std::hint::black_box(0x01234567u32).swap_bytes() == 0x67452301);
    assert!(std::hint::black_box(0x0123456789abcdefu64).swap_bytes() == 0xefcdab8967452301);
    assert!(std::hint::black_box(0x12u8).reverse_bits() == 0x48);
    assert!(std::hint::black_box(0x1234u16).reverse_bits() == 0x2c48);
    assert!(std::hint::black_box(0x01234567u32).reverse_bits() == 0xe6a2c480);
    assert!(std::hint::black_box(0x0123456789abcdefu64).reverse_bits() == 0xf7b3d591e6a2c480);
    let wide = std::hint::black_box(0x0123456789abcdef_fedcba9876543210u128);
    assert!(wide.swap_bytes() == SWAPPED);
    assert!(wide.swap_bytes().swap_bytes() == wide);
    assert!(std::hint::black_box(i8::MIN).swap_bytes() == i8::MIN);
    assert!(std::hint::black_box(-1i16).swap_bytes() == -1);
    assert!(std::hint::black_box(i32::MIN).swap_bytes() == 128);
    assert!(std::hint::black_box(i64::MIN).swap_bytes() == 128);
    assert!(std::hint::black_box(i128::MIN).swap_bytes() == 128);
    assert!(wide.reverse_bits() == 0x084c2a6e195d3b7f_f7b3d591e6a2c480);
    assert!(wide.reverse_bits().reverse_bits() == wide);
    assert!(std::hint::black_box(i8::MIN).reverse_bits() == 1);
    assert!(std::hint::black_box(-1i16).reverse_bits() == -1);
    assert!(std::hint::black_box(i32::MIN).reverse_bits() == 1);
    assert!(std::hint::black_box(i64::MIN).reverse_bits() == 1);
    assert!(std::hint::black_box(i128::MIN).reverse_bits() == 1);
    assert!(std::hint::black_box(0u128).reverse_bits() == 0);
    assert!(std::hint::black_box(u128::MAX).reverse_bits() == u128::MAX);
    unsafe {
        puts(b"bit reversal passed\0".as_ptr());
    }
}
