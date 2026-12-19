#![feature(arbitrary_self_types)]

use std::ops::Deref;

struct Ptr<T>(T);
impl<T> Deref for Ptr<T> {
    type Target = T;

    fn deref(&self) -> &T {
        &self.0
    }
}

struct Value(u32);
impl Value {
    fn get(self: &Ptr<Self>) -> u32 {
        self.0.0
    }

    fn take(self: Ptr<Self>) -> u32 {
        self.0.0
    }
}

fn main() {
    let ptr = Ptr(Value(3));
    assert_eq!(ptr.get(), 3);
    assert_eq!((&ptr).get(), 3);
    assert_eq!(Ptr(Ptr(Value(4))).get(), 4);
    assert_eq!(ptr.take(), 3);
}
