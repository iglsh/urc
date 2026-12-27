//! What takes itself to be decided, or ever more.
use std::ops::Deref;

trait Foo {}
struct W<T>(T);
impl<T, U> Foo for W<(W<T>, W<U>)>
where
    W<T>: Foo,
    W<U>: Foo,
{
}
fn foo<T: Foo>() {}

trait Of<V> {}
struct A;
struct B;
impl<V> Of<V> for A
where
    A: Of<V>,
    B: Of<V>,
{
}
impl<V> Of<V> for B where A: Of<V> {}
fn of<T: Of<V>, V>() {}

trait Closed {}
impl<T> Closed for Vec<T> where Vec<T>: Closed {}
fn closed<T: Closed>() {}

struct Cyclic;
impl Deref for Cyclic {
    type Target = Cyclic;
    fn deref(&self) -> &Cyclic {
        self
    }
}

enum Empty {}
type Alias = Empty;

fn main() {
    foo::<W<_>>(); //~ E0275
    of::<A, u8>(); //~ E0275
    closed::<Vec<u8>>(); //~ E0275
    Cyclic.missing(); //~ E0055 E0599
    let _ = Alias { value: 0 }; //~ E0071
    let a = &[];
    let b: &Vec<u8> = &vec![];
    a > b; //~ E0369
}
