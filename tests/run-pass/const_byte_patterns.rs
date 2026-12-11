const fn tag(input: &[u8]) -> u32 {
    match input {
        b"" => 0,
        b"abc" => 1,
        b"ab\0" => 2,
        _ => 3,
    }
}
const fn word(input: &str) -> u32 {
    match input.as_bytes() {
        b"" => 7,
        b"\xc3\xa9" => 11,
        b"abc" => 13,
        _ => 17,
    }
}
static TAGS: [u32; 5] = [
    tag(b""),
    tag(b"abc"),
    tag(b"ab\0"),
    tag(b"abcd"),
    tag(b"xbc"),
];
static WORDS: [u32; 4] = [word(""), word("é"), word("abc"), word("x")];
fn main() {
    println!("{:?} {:?}", TAGS, WORDS);
}
