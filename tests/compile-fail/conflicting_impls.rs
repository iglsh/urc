//! Impls for the same types, also for those that another crate may have.
#[derive(Clone)] //~ E0119
struct A;
impl Clone for A {
    fn clone(&self) -> A {
        A
    }
}
trait Storage {
    type Error;
}
struct Failed<S: Storage>(S::Error);
impl<S: Storage> From<S::Error> for Failed<S> { //~ E0119
    fn from(error: S::Error) -> Failed<S> {
        Failed(error)
    }
}
trait Sweet {}
impl<T: Copy> Sweet for T {}
impl<T> Sweet for Box<T> {} //~ E0119
impl Sweet for A {}
trait Partial: Copy {}
trait Complete: Partial {}
impl<T: Complete> Partial for T {}
impl<T> Complete for T {} //~ E0277
#[derive(PartialEq, Eq)]
struct F(f32); //~ E0277
struct OnlyCopy<T: Copy>(T);
struct Function<T>(fn(OnlyCopy<T>)); //~ E0277
fn main() {
    let _ = None::<OnlyCopy<String>>; //~ E0277
}
