// What `impl Trait` hides counts for the implementations of what is made with it, and pointers
// to methods of trait objects.
use std::fmt::Debug;
use std::mem::{align_of, size_of};

fn double(n: u8) -> impl Iterator<Item = u8> {
    vec![n, n].into_iter()
}
fn pairs<I: Iterator<Item = u8>>(iter: I) -> impl Iterator<Item = (u8, u8)> {
    iter.zip(vec![7, 8, 9].into_iter().flat_map(double))
}

trait Arena {
    type Dyn: ?Sized;
}
#[allow(dead_code)]
struct Tail<A: Arena> {
    first: u8,
    last: A::Dyn,
}
struct Slices;
impl Arena for Slices {
    type Dyn = [u16];
}
struct Objects;
impl Arena for Objects {
    type Dyn = dyn Debug;
}
struct Plain;
impl Arena for Plain {
    type Dyn = u64;
}

#[repr(align(0x1_00))]
struct Hex(#[allow(dead_code)] u8);
#[repr(C, packed(0b10))]
struct Packed(#[allow(dead_code)] u8, #[allow(dead_code)] u32);

trait Name {
    fn name(&self) -> String;
    fn set(&mut self, to: u32);
}
impl Name for u32 {
    fn name(&self) -> String {
        format!("u32 {self}")
    }
    fn set(&mut self, to: u32) {
        *self = to;
    }
}
const NAME: fn(&(dyn Name + 'static)) -> String = <dyn Name>::name;

// Derived code isn't confused by other traits' methods.
trait Confusing {
    fn field(&self, _: impl Sized) {
        panic!()
    }
    fn debug_tuple(&self, _: &str) {
        panic!()
    }
}
impl<T> Confusing for T {}
#[derive(Debug)]
#[allow(dead_code)]
struct Both(u8, Inner);
#[derive(Debug)]
#[allow(dead_code)]
struct Inner {
    a: u8,
    r#type: &'static str,
}

#[allow(deprecated, invalid_value)]
fn uninitialized() {
    let _: () = unsafe { std::mem::uninitialized() };
    let _: [Slices; 2] = unsafe { std::mem::uninitialized() };
    let _: (u8, [u32; 3]) = unsafe { std::mem::uninitialized() };
}

fn main() {
    let mut twice = [1, 2, 3].into_iter().flat_map(double);
    for (a, b) in twice.by_ref().take(3).zip([4, 5, 6, 7].iter()) {
        print!("{a}{b} ");
    }
    println!("{:?}", twice.collect::<Vec<_>>());
    println!("{:?}", pairs(double(1).chain(double(2))).collect::<Vec<_>>());

    let word = size_of::<usize>();
    println!("{}", size_of::<&Tail<Slices>>() / word);
    println!("{}", size_of::<&Tail<Objects>>() / word);
    println!("{}", size_of::<&Tail<Plain>>() / word);
    println!("{} {}", align_of::<Hex>(), size_of::<Packed>());

    println!("{}", (ToString::to_string as fn(&(dyn ToString + 'static)) -> String)(&"foo"));
    let mut n = 5u32;
    let set: fn(&mut (dyn Name + 'static), u32) = Name::set;
    set(&mut n, 6);
    println!("{} {}", NAME(&n), [NAME; 2].map(|f| f(&7u32)).join(" "));
    println!("{:?}", Both(1, Inner { a: 2, r#type: "x" }));
    uninitialized();
}
