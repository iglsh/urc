use std::fmt::Debug;
use std::marker::PhantomData;
trait EqDebug<T>: PartialEq<T> + Debug {
    type Assoc;
}
impl<S, T> EqDebug<T> for S
where
    S: PartialEq<T> + Debug,
{
    type Assoc = bool;
}
fn a() {
    match (&(0 as u8), &0) {
        (a, b) => println!("{}", *a == *b),
    }
}
fn b() {
    match (
        &(PhantomData as PhantomData<<i32 as ToOwned>::Owned>),
        &PhantomData,
    ) {
        (a, b) => println!("{}", *a == *b),
    }
}
fn c() {
    match (&(&0 as &dyn EqDebug<i32, Assoc = bool>), &&0) {
        (a, b) => println!("{}", **a == **b),
    }
}
fn main() {
    a();
    b();
    c();
    d();
}
fn d() {
    match (&(&[0] as &[i32]), &[1]) {
        (a, b) => println!("{}", *a == *b),
    }
    match (&(&[0u8, 3] as &[u8]).len(), &(&[1u16, 2] as &[u16])[1]) {
        (a, b) => println!("{a} {b}"),
    }
    let x: &&[u32] = &(&[7u32, 8] as &[u32]);
    println!("{x:?}");
    let d: &&dyn std::fmt::Debug = &(&5u8 as &dyn std::fmt::Debug);
    println!("{d:?}");
    match (&(0 as *const () as *mut _), &(1 as *mut ())) {
        (a, b) => println!("{}", *a == *b),
    }
}
