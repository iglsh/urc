#![allow(dead_code)]
trait Source {
    type Output;
    fn source(self) -> Self::Output;
}
trait Adapter {
    type Item;
    fn adapt(self) -> Self::Item;
}
impl<T: Source> Adapter for T {
    type Item = T::Output;
    fn adapt(self) -> Self::Item {
        self.source()
    }
}
type Identity<T> = T;
trait Marker {
    fn mark(&self) -> u32;
}
impl<T: Source> Marker for Identity<T> {
    fn mark(&self) -> u32 {
        42
    }
}
trait Borrowed {
    fn borrowed(self) -> u32;
}
impl<T> Borrowed for &T {
    fn borrowed(self) -> u32 {
        17
    }
}
fn generic<T: Source>(value: T) -> T::Output {
    value.adapt()
}
fn aliased<T: Source>(value: &T) -> u32 {
    value.mark()
}
fn references<T>(value: &T) -> u32 {
    value.borrowed()
}
struct Concrete;
impl Source for Concrete {
    type Output = u32;
    fn source(self) -> u32 {
        23
    }
}
fn main() {
    let _: u32 = generic(Concrete);
    let _: u32 = aliased(&Concrete);
    let _: u32 = references(&Concrete);
}
