use core::sync::atomic::{AtomicUsize, Ordering};
unsafe extern "C" {
    fn puts(value: *const u8) -> i32;
}
#[derive(Copy, Clone)]
enum Mode {
    Auto,
    Always,
    Never,
}
const fn mode_value(mode: Mode) -> usize {
    match mode {
        Mode::Auto => 3,
        Mode::Always => 17,
        Mode::Never => 41,
    }
}
static STATE: AtomicUsize = AtomicUsize::new(mode_value(Mode::Always));
static MODE: Mode = Mode::Never;
const fn fill_pointer(pointer: *mut u8) {
    unsafe {
        core::ptr::write_bytes(pointer, 0x91, 17);
    }
}
const fn bytes() -> [u8; 32] {
    let mut output = [3_u8; 32];
    let pointer = output.as_mut_ptr();
    unsafe {
        fill_pointer(pointer.add(3));
    }
    output[0] = 5;
    output[31] = 7;
    assert!(unsafe { *pointer.add(3) } == 0x91);
    assert!(output[19] == 0x91);
    output
}
const fn words() -> [u32; 8] {
    let mut output = [0_u32; 8];
    unsafe {
        core::ptr::write_bytes(output.as_mut_ptr().add(2), 0xab, 3);
    }
    output
}
const fn no_write() -> [u8; 2] {
    let mut output = [17_u8, 23];
    unsafe {
        core::ptr::write_bytes(output.as_mut_ptr().add(2), 0, 0);
    }
    output
}
const BYTES: [u8; 32] = bytes();
const WORDS: [u32; 8] = words();
const UNCHANGED: [u8; 2] = no_write();
const ZEROED: [u64; 4] = unsafe { core::mem::MaybeUninit::zeroed().assume_init() };
const ARITHMETIC: (u64, i8, (u8, bool), u32, u32, u32) = (
    u64::MAX.wrapping_add(2).wrapping_mul(3),
    i8::MIN.saturating_sub(1),
    200_u8.overflowing_add(100),
    0_u128.leading_zeros(),
    (1_u128 << 100).trailing_zeros(),
    u128::MAX.count_ones(),
);
const fn wrapping_pointer() -> [u8; 2] {
    let mut data = [17_u8, 23];
    let pointer = data.as_mut_ptr().wrapping_add(64).wrapping_sub(64);
    unsafe {
        core::ptr::write_bytes(pointer, 91, 2);
    }
    data
}
const WRAPPING: [u8; 2] = wrapping_pointer();
const fn large_table() -> [u32; 2048] {
    let mut result = [0_u32; 2048];
    let mut i = 0;
    while i < 8192 {
        result[i % 2048] = (i * i + 17) as u32;
        i += 1;
    }
    result
}
const LARGE: [u32; 2048] = large_table();
fn main() {
    assert!(LARGE[0] == 37748753 && LARGE[2047] == 67092498);
    assert!(ARITHMETIC.0 == 3 && ARITHMETIC.1 == i8::MIN);
    assert!(ARITHMETIC.2.0 == 44 && ARITHMETIC.2.1);
    assert!(ARITHMETIC.3 == 128 && ARITHMETIC.4 == 100 && ARITHMETIC.5 == 128);
    assert!(WRAPPING[0] == 91 && WRAPPING[1] == 91);
    assert!(STATE.load(Ordering::Relaxed) == 17);
    assert!(mode_value(MODE) == 41 && mode_value(Mode::Auto) == 3);
    assert!(BYTES[0] == 5 && BYTES[31] == 7);
    let mut i = 1;
    while i < 31 {
        assert!(BYTES[i] == if i >= 3 && i < 20 { 0x91 } else { 3 });
        i += 1;
    }
    i = 0;
    while i < 8 {
        assert!(WORDS[i] == if i >= 2 && i < 5 { 0xabababab } else { 0 });
        i += 1;
    }
    assert!(UNCHANGED[0] == 17 && UNCHANGED[1] == 23);
    assert!(ZEROED[0] == 0 && ZEROED[3] == 0);
    unsafe {
        puts(b"constant memory passed\0".as_ptr());
    }
}
