#![feature(type_alias_impl_trait)]
use std::fmt::Debug;
trait Er: Copy {
    type St: Copy + Debug;
    fn st(self) -> Self::St;
    fn un(s: Self::St) -> Self;
}
impl Er for u32 {
    type St = [u8; 4];
    fn st(self) -> [u8; 4] {
        self.to_le_bytes()
    }
    fn un(s: [u8; 4]) -> u32 {
        u32::from_le_bytes(s)
    }
}
impl Er for bool {
    type St = u8;
    fn st(self) -> u8 {
        self as u8
    }
    fn un(s: u8) -> bool {
        s == 1
    }
}
#[derive(Clone, Copy, Debug)]
struct Data<S: Copy> {
    d: S,
}
type Erased<T: Er> = Data<impl Copy + Debug>;
#[define_opaque(Erased)]
fn erase<U: Er>(x: U) -> Erased<U> {
    Data::<<U as Er>::St> { d: x.st() }
}
#[define_opaque(Erased)]
fn restore<A, T: Er>(_: A, e: Erased<T>) -> T {
    let Data { d }: Data<<T as Er>::St> = e;
    T::un(d)
}
type Pair<A, B> = impl Iterator<Item = (B, A)>;
#[define_opaque(Pair)]
fn pair<X, Y>(x: X, y: Y) -> Pair<X, Y> {
    std::iter::once((y, x))
}
fn main() {
    let e = erase(77u32);
    let f = erase(true);
    println!("{:?} {:?} {}", e, f, std::mem::size_of_val(&f));
    println!("{} {}", restore((), e), restore(1, f));
    println!("{:?}", pair(1, "x").next());
}
