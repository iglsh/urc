fn take<T>(_: &mut T) {}
fn read<T>(_: &T) {}
fn require<F: FnMut() + Send>(_: F) {}
fn require_once<F: FnOnce() -> R + Send, R>(_: F) {}
fn reborrow<T: Send>(value: &mut T) {
    require(|| take(value));
}
fn consumed<T: Send>(value: &mut T) {
    require_once(|| Some(value));
}
fn nested_callable(value: &mut u32) {
    let mut visit = |amount| *value += amount;
    let mut outer = || visit(1);
    let callback: &mut dyn FnMut() = &mut outer;
    callback();
    callback();
}
fn boxed_callable(value: &mut u32) {
    let mut visit = Box::new(|amount| *value += amount);
    let mut outer = || visit(1);
    let _: &mut dyn FnMut() = &mut outer;
}
fn main() {}
