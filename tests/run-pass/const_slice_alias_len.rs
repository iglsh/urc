mod atom {
    mod known {
        pub const ALL_TEXTS: &[&[u8]] = &[b"a", b"b", b"c"];
    }
    pub const KNOWN_TEXTS: &[&[u8]] = known::ALL_TEXTS;
}
use atom::KNOWN_TEXTS;
#[derive(Default)]
struct Bits([u64; KNOWN_TEXTS.len().div_ceil(64)]);
fn main() { assert_eq!(Bits::default().0, [0]); }
