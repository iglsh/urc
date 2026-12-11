use std::sync::atomic::{AtomicUsize, Ordering};

static DROPS: AtomicUsize = AtomicUsize::new(0);
trait Base {
    fn base(&self) -> u32;
}
trait Left: Base {
    fn left(&self) -> u32;
}
trait Right<T>: Base {
    fn right(&self, value: T) -> T;
}
trait Combined: Left + Right<u32> {
    fn combined(&self) -> u32;
}
struct Value(u32);
impl Base for Value {
    fn base(&self) -> u32 {
        self.0
    }
}
impl Left for Value {
    fn left(&self) -> u32 {
        self.0 + 1
    }
}
impl Right<u32> for Value {
    fn right(&self, value: u32) -> u32 {
        self.0 + value
    }
}
impl Combined for Value {
    fn combined(&self) -> u32 {
        self.0 + 3
    }
}
impl Drop for Value {
    fn drop(&mut self) {
        DROPS.fetch_add(1, Ordering::SeqCst);
    }
}
fn verify(value: &(dyn Combined + Send + Sync)) {
    let left: &dyn Left = value;
    let right: &dyn Right<u32> = value;
    let base: &dyn Base = right;
    assert!(value.combined() == 43);
    assert!(left.left() == 41 && left.base() == 40);
    assert!(right.right(2) == 42 && base.base() == 40);
}
fn main() {
    let value = Value(40);
    verify(&value);
    let owned: Box<dyn Combined + Send + Sync> = Box::new(Value(40));
    let right: Box<dyn Right<u32>> = owned;
    assert!(right.right(2) == 42);
    let base: Box<dyn Base> = right;
    assert!(base.base() == 40);
    drop(base);
    assert!(DROPS.load(Ordering::SeqCst) == 1);
    drop(value);
    assert!(DROPS.load(Ordering::SeqCst) == 2);
}
