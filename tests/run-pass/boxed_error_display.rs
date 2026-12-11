use std::fmt;
struct Wrapped(Box<dyn std::error::Error>);
impl fmt::Display for Wrapped {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(out)
    }
}
fn main() {
    let value = Wrapped(Box::new(std::io::Error::other("example")));
    assert_eq!(format!("{value}"), "example");
}
