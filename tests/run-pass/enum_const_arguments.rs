#![feature(adt_const_params)]
#![allow(incomplete_features)]
use std::marker::ConstParamTy;
#[derive(Clone, Copy, PartialEq, Eq, Debug, ConstParamTy)]
enum Side {
    Client,
    Server,
}
#[derive(Clone, Copy, PartialEq, Eq, Debug, ConstParamTy)]
#[repr(i8)]
enum Neg {
    A = -5,
    B,
    C = 100,
}
impl Side {
    const DEF: Side = Side::Server;
}
const S: Side = Side::Client;
struct G<const X: Side>(u32);
struct Gs {
    c: G<{ Side::Client }>,
    s: G<{ Side::Server }>,
}
impl AsMut<G<{ Side::Client }>> for Gs {
    fn as_mut(&mut self) -> &mut G<{ Side::Client }> {
        &mut self.c
    }
}
impl AsMut<G<{ Side::Server }>> for Gs {
    fn as_mut(&mut self) -> &mut G<{ Side::Server }> {
        &mut self.s
    }
}
impl Gs {
    fn bump<const X: Side>(&mut self) -> u32
    where
        Self: AsMut<G<X>>,
    {
        let g: &mut G<X> = self.as_mut();
        g.0 += 1;
        match X {
            Side::Client => g.0,
            Side::Server => g.0 * 100,
        }
    }
    fn outer<const X: Side>(&mut self) -> u32
    where
        Self: AsMut<G<X>>,
    {
        self.bump::<X>() + self.bump::<{ X }>()
    }
}
struct Op<const F: Neg>;
trait D<R> {
    fn run(&self) -> R;
}
impl D<u8> for Op<{ Neg::A }> {
    fn run(&self) -> u8 {
        1
    }
}
impl D<&'static str> for Op<{ Neg::B }> {
    fn run(&self) -> &'static str {
        "b"
    }
}
impl D<i32> for Op<{ Neg::C }> {
    fn run(&self) -> i32 {
        9
    }
}
fn go<const F: Neg, R>() -> R
where
    Op<F>: D<R>,
{
    println!("{:?} {}", F, F as i8);
    Op::<F>.run()
}
fn name<const F: Neg>() -> &'static str {
    std::any::type_name::<Op<F>>()
}
fn same(_: G<{ S }>) -> G<{ Side::Client }> {
    G::<{ Side::Client }>(4)
}
fn main() {
    let mut g = Gs { c: G(1), s: G(2) };
    println!(
        "{} {}",
        g.bump::<{ Side::Client }>(),
        g.outer::<{ Side::Server }>()
    );
    println!("{}", g.outer::<S>());
    println!(
        "{} {} {}",
        go::<{ Neg::A }, _>(),
        go::<{ Neg::B }, _>(),
        go::<{ Neg::C }, i32>()
    );
    let _ = name::<{ Neg::A }>();
    println!("{}", same(G::<{ Side::Client }>(3)).0);
    println!("{:?}", Side::DEF);
    println!(
        "{}",
        std::any::TypeId::of::<G<{ S }>>() == std::any::TypeId::of::<G<{ Side::Client }>>()
    );
    println!(
        "{}",
        std::any::TypeId::of::<G<{ Side::Server }>>()
            == std::any::TypeId::of::<G<{ Side::Client }>>()
    );
}
