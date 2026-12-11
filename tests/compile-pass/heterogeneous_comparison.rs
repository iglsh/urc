use std::borrow::Cow;
enum Host<S> { Domain(S), Empty }
impl<S: PartialEq<T>, T> PartialEq<Host<T>> for Host<S> {
    fn eq(&self, other: &Host<T>) -> bool {
        match (self, other) {
            (Self::Domain(a), Host::Domain(b)) => a == b,
            (Self::Empty, Host::Empty) => true,
            _ => false,
        }
    }
}
fn compare(host: Host<Cow<'_, str>>) -> bool {
    host == Host::Domain(String::new())
}
fn homogeneous(value: Option<u32>) -> bool { value == None }
fn constructor_reborrow(value: Option<&u8>, other: &mut u8) -> bool {
    value == Some(other)
}
fn main() {}
