#![feature(ascii_char)]
unsafe extern "C" {
    fn printf(fmt: *const u8, ...) -> i32;
}
const POW10: [u32; 10] = [
    1,
    10,
    100,
    1000,
    10_000,
    100_000,
    1_000_000,
    10_000_000,
    100_000_000,
    1_000_000_000,
];
const BIG: [u64; 3] = [1, 0x1234_5678_9abc_def0, u64::MAX];
const SIGNED: [i16; 4] = [-7, 0, 300, -32000];
const HEX: [core::ascii::Char; 16] = *b"0123456789abcdef".as_ascii().unwrap();
const ASCII: [core::ascii::Char; 3] = *b"\0A\x7f".as_ascii().unwrap();
fn main() {
    let i = 4usize;
    unsafe {
        printf(
            "%u %llu %d %u %u %u %u\n\0" as *const str as *const u8,
            POW10[i],
            BIG[i - 3],
            SIGNED[i - 1] as i32,
            HEX[10] as u32,
            ASCII[0] as u32,
            ASCII[1] as u32,
            ASCII[2] as u32,
        );
    }
}
