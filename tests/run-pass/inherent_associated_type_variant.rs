#![feature(inherent_associated_types)]
#![allow(incomplete_features)]
struct EntryPoint;
enum Kind {
    Main,
}
impl EntryPoint {
    type Kind = Kind;
}
fn create() -> EntryPoint::Kind {
    EntryPoint::Kind::Main
}
fn main() {
    assert!(matches!(create(), Kind::Main));
}
