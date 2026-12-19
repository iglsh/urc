#![feature(arbitrary_self_types)]
use std::ops::Deref;

struct Target;
struct Ptr(Target);

impl Deref for Ptr {
    type Target = Target;
    fn deref(&self) -> &Target {
        &self.0
    }
}

impl Ptr {
    fn get(&self) {}
}

impl Target {
    fn get(self: &Ptr) {}
}

fn main() {
    Ptr(Target).get();
}
