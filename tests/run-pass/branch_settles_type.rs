// The first branch settles the type a method is looked up for in the second.
use std::marker::PhantomData;
struct Wrap<S, D>(S, PhantomData<D>);
impl<S, D> Wrap<S, D> {
    const fn new(s: S) -> Self {
        Wrap(s, PhantomData)
    }
}
impl<'a, S: ?Sized, D: ?Sized> Wrap<&'a S, &'a D> {
    const fn helper(self) -> &'a D {
        loop {}
    }
}
impl<'a, S, D> Wrap<&'a S, &'a D> {
    const unsafe fn go(self) -> &'a D {
        panic!("sized")
    }
}
trait Alt<'a> {
    type Dst: ?Sized;
    fn go(self) -> &'a Self::Dst;
}
trait Good {
    fn good<'a>() -> &'a Self {
        loop {}
    }
}
impl Good for [u8; 4] {}
impl<T> Good for [T] {
    fn good<'a>() -> &'a Self {
        &[]
    }
}
impl<'a, S: ?Sized, D: ?Sized> Alt<'a> for Wrap<&'a S, &'a D>
where
    S: Good,
    D: Good,
{
    type Dst = D;
    fn go(self) -> &'a D {
        D::good()
    }
}
macro_rules! tr { ($e:expr) => {{ let e: &_ = $e; if false { struct A<'a, U: ?Sized + Good>(&'a U); if true { let u = A(loop {}); u.0 } else { let u = A(loop {}); u.0 } } else { let t = Wrap::new(e); if false { t.helper() } else { unsafe { t.go() } } } }} }
fn main() {
    let a = [0u8, 1, 2, 3];
    let x: &[[u8; 2]] = tr!(&a);
    println!("{}", x.len());
}
