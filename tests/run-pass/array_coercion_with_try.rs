fn format(bytes: &[u8]) -> Option<Vec<u8>> {
    Some([b"...", bytes.strip_suffix(b"[]")?].concat())
}
fn main() {
    assert_eq!(format(b"abc[]").as_deref(), Some(b"...abc".as_slice()));
}
