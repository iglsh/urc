struct Value<T>(T);
type Alias = Value<u32>;
impl From<u32> for Alias {
    fn from(value: u32) -> Self {
        Self(value)
    }
}
fn main() {
    assert_eq!(Alias::from(42).0, 42);
}
