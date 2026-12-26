// `PhantomData<T>` is only `Send` when `T` is, so one impl is left here.
use std::marker::PhantomData;

struct Invalid;
trait AmbiguousIfSend<A> {
    fn name(&self) -> &'static str {
        "not Send"
    }
}
impl<T: ?Sized> AmbiguousIfSend<()> for T {}
impl<T: ?Sized + Send> AmbiguousIfSend<Invalid> for T {}

struct Marked(#[allow(dead_code)] PhantomData<*mut ()>);

fn main() {
    let marker: PhantomData<*mut ()> = PhantomData;
    println!("{}", AmbiguousIfSend::name(&marker));
    println!("{}", AmbiguousIfSend::name(&Marked(PhantomData)));
}
