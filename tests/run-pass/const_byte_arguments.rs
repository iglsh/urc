const fn byte_width(bytes: &[u8]) -> usize {
    if bytes.is_empty() {
        0
    } else if bytes[0].is_ascii_lowercase() {
        bytes.len()
    } else {
        bytes.len() + 1
    }
}

const fn text_width(text: &str) -> usize {
    byte_width(text.as_bytes())
}

type Text = [u8; text_width("aé")];
type Uppercase = [u8; byte_width(b"Z\x00")];
type Empty = [u8; byte_width(b"")];

trait ExpectedLength {}
impl ExpectedLength for [u8; 3] {}
impl ExpectedLength for [u8; 0] {}

fn check<T: ExpectedLength>() {}

fn main() {
    check::<Text>();
    check::<Uppercase>();
    check::<Empty>();
}
