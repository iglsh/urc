// Each line with something that can't be of an item names its code.
use std::fmt::{Debug, Display};
use std::rc::Rc;

struct Plain;
struct Of<T>(T);
struct Copies<T: Clone>(T);

trait Shape {
    fn area(&self) -> u32;
    fn grow(&mut self, by: u32);
}

impl Shape for Plain { //~ E0046
    fn area(&self) -> u32 {
        1
    }
}

impl Shape for u8 {
    fn area(&self, more: u32) -> u32 { //~ E0050
        more
    }
    fn grow(&mut self, by: u8) {} //~ E0053
}

impl Shape for u16 {
    fn area() -> u32 { //~ E0186
        1
    }
    fn grow(&mut self, by: u32) {}
}

trait Named {}
impl<T: Clone> Named for T {}
impl Named for u8 {} //~ E0119

impl Clone for Vec<Plain> { //~ E0117
    fn clone(&self) -> Self {
        Vec::new()
    }
}

impl<T> Display for T { //~ E0210
    fn fmt(&self, _: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        Ok(())
    }
}

impl Of<u8> {
    fn twice() {} //~ E0592
}
impl<T> Of<T> {
    fn twice() {}
}

impl Vec<u8> { //~ E0116
    fn another() {}
}

impl Copy for Plain {} //~ E0277
impl Drop for Of<u8> { //~ E0366
    fn drop(&mut self) {}
}

struct Unused<T>; //~ E0392
struct Endless(Option<Endless>); //~ E0072

fn bounds(_: Copies<Plain>) {} //~ E0277
fn unsized_argument(_: [u8]) {} //~ E0277
struct Unsized {
    text: str, //~ E0277
    size: u8,
}

trait Makes {
    fn new() -> Self;
}
fn object(_: &dyn Makes) {} //~ E0038

trait Allowed: Debug {
    fn new() -> Self
    where
        Self: Clone;
    fn shared(self: Rc<Self>);
}
fn allowed(_: &dyn Allowed) {}

fn ordinary() -> u8 {
    1
}
const CALLS: u8 = ordinary(); //~ E0015

fn main() {}
