fn take<T>(_: &mut T) {}
fn read<T>(_: &T) {}
fn require<F: FnMut() + Send>(_: F) {}
fn require_once<F: FnOnce() -> R + Send, R>(_: F) {}
fn reborrow<T: Send>(value: &mut T) {
    require(|| read(&*value));
}
fn require_mut<F: FnMut()>(_: F) {}
fn consuming_nested_callable(value: String) {
    let once = || drop(value);
    require_mut(|| once());
}
fn consumed<T: Send>(value: &mut T) {
    require_once(|| Some(value));
}
fn main() {}
