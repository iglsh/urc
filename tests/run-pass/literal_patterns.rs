unsafe extern "C" {
    fn printf(fmt: *const u8, ...) -> i32;
}
const WORD: &str = "abc";
const CONTINUED: &str = "\
    abc";
fn word(s: &str) -> u32 {
    match s {
        "" => 0,
        "a" | WORD => 1,
        "é" => 2,
        "\0x" => 3,
        "ab" if s.len() == 2 => 4,
        _ => 9,
    }
}
fn section(s: &[u8]) -> u32 {
    match s {
        b"" => 0,
        b"ab" | b"abc" => 1,
        b".data.rel.ro" => 2,
        b"\0x" => 3,
        _ => 9,
    }
}
fn fixed(s: &[u8; 2]) -> u32 {
    match s {
        b"ab" => 1,
        b"ac" => 2,
        _ => 9,
    }
}
fn main() {
    assert!(CONTINUED==WORD);
    for s in ["", "a", "abc", "ab", "abcx", "é", "éz", "\0x", "zzz"] {
        unsafe {
            printf(
                "%u %u\n\0" as *const str as *const u8,
                word(s),
                section(s.as_bytes()),
            );
        }
    }
    unsafe {
        printf(
            "%u %u %u %u\n\0" as *const str as *const u8,
            section(b".data.rel.ro"),
            fixed(b"ab"),
            fixed(b"ac"),
            fixed(b"ad"),
        );
    }
}
