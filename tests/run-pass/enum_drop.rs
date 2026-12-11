use core::num::NonZeroU8;
use core::sync::atomic::{AtomicUsize, Ordering};
unsafe extern "C" {
    fn puts(value: *const u8) -> i32;
}
static ORDER: AtomicUsize = AtomicUsize::new(0);
fn mark(value: usize) {
    ORDER.store(
        ORDER.load(Ordering::Relaxed) * 10 + value,
        Ordering::Relaxed,
    );
}
struct Item(usize);
impl Drop for Item {
    fn drop(&mut self) {
        mark(self.0);
    }
}
enum Ordinary {
    Empty,
    One(Item),
    Pair(Item, Item),
}
#[repr(i16)]
enum Explicit {
    Negative(Item) = -300,
    Pair(Item, Item) = 1024,
    Empty = 30000,
}
impl Drop for Explicit {
    fn drop(&mut self) {
        mark(9);
    }
}
struct NonZero(NonZeroU8);
impl Drop for NonZero {
    fn drop(&mut self) {
        mark(self.0.get() as usize);
    }
}
struct Boolean(bool);
impl Drop for Boolean {
    fn drop(&mut self) {
        mark(if self.0 { 2 } else { 1 });
    }
}
enum Niches {
    First,
    Second,
    Third,
    Value(Boolean),
}
enum Nested {
    Empty,
    Values([Ordinary; 2]),
    Optional(Option<NonZero>),
}
enum Single {
    Value(Item, Item),
}
fn check<T>(mut value: T, expected: usize) {
    ORDER.store(0, Ordering::Relaxed);
    unsafe {
        core::ptr::drop_in_place(&raw mut value);
    }
    core::mem::forget(value);
    assert!(ORDER.load(Ordering::Relaxed) == expected);
}
fn main() {
    check(Ordinary::Empty, 0);
    check(Ordinary::One(Item(3)), 3);
    check(Ordinary::Pair(Item(1), Item(2)), 12);
    check(Explicit::Negative(Item(4)), 94);
    check(Explicit::Pair(Item(5), Item(6)), 956);
    check(Explicit::Empty, 9);
    check(None::<NonZero>, 0);
    check(Some(NonZero(NonZeroU8::new(7).unwrap())), 7);
    check(Niches::First, 0);
    check(Niches::Second, 0);
    check(Niches::Third, 0);
    check(Niches::Value(Boolean(false)), 1);
    check(Niches::Value(Boolean(true)), 2);
    check(Nested::Empty, 0);
    check(
        Nested::Values([Ordinary::One(Item(1)), Ordinary::Pair(Item(2), Item(3))]),
        123,
    );
    check(
        Nested::Optional(Some(NonZero(NonZeroU8::new(8).unwrap()))),
        8,
    );
    check(Single::Value(Item(4), Item(5)), 45);
    check(core::mem::ManuallyDrop::new(Ordinary::One(Item(9))), 0);
    ORDER.store(0, Ordering::Relaxed);
    core::mem::drop(Ordinary::Pair(Item(1), Item(2)));
    assert!(ORDER.swap(0, Ordering::Relaxed) == 12);
    let drop_function: fn(Ordinary) = core::mem::drop;
    drop_function(Ordinary::One(Item(3)));
    assert!(ORDER.swap(0, Ordering::Relaxed) == 3);
    core::mem::drop([Ordinary::One(Item(4)), Ordinary::One(Item(5))]);
    assert!(ORDER.load(Ordering::Relaxed) == 45);
    unsafe {
        puts(b"enum drops passed\0".as_ptr());
    }
}
