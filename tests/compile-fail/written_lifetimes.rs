//! Lifetimes that are written in bodies, statics and constants.
use std::cell::Cell;
use std::fmt::Debug;
fn needs<T: 'static>(_: T) {}
fn any<T>(t: T) -> T {
    t
}
struct S<'a>(&'a u32);
struct N<T> {
    v: T,
}
impl<'a> S<'a> {
    fn new(x: &'a u32) -> Self {
        S(x)
    }
}
fn a1<'a>(x: &'a u32) {
    let _y: &'static u32 = x; //~ ERROR
}
fn a2<'a>(x: &'a u32) {
    any::<&'static u32>(x); //~ E0521
}
fn a3<'a>(x: &'a u32) {
    let _ = N::<&'static u32> { v: x }; //~ ERROR
}
fn a4<'a>(x: &'a u32) {
    let _ = x as &'static u32; //~ ERROR
}
fn a5<'a>(x: &'a u32) {
    S::<'static>::new(x); //~ E0521
}
fn a6<'a>(_: &'a u32) {
    let z = 1;
    let _p: &'a u32 = &z; //~ E0597
}
fn a7<'a>(x: &'a u32) {
    let _b: Box<dyn Debug + 'static> = Box::new(x); //~ ERROR
}
fn a8<'a, 'b>(x: &'a u32, y: &'b u32) {
    let mut _z: &'a u32 = x; //~ ERROR
    _z = y;
}
fn a9<'a>(x: &'a u32) {
    let f = |_: &'static u32| ();
    f(x); //~ E0521
}
  // fine
fn b1<'a>(x: &'a u32) {
    let _y: &'a u32 = x;
    let z = 1;
    let _q: &u32 = &z;
    let _b: Box<dyn Debug> = Box::new(&z);
}
fn b2<'a>(x: &'a u32) -> &'a u32 {
    let mut y: &'a u32 = &5;
    if *x > 1 {
        y = x
    }
    any::<&'a u32>(y)
}
fn b3<'a>(x: &'a u32) {
    let mut v = x as &'a u32;
    let z = 1;
    v = &z;
    let _ = v;
}
fn b4<'a>(x: &'a u32) {
    let s = S::<'a>::new(x);
    let _t: S<'_> = s;
    let mut w = N::<&'a u32> { v: x };
    let z = 2;
    w.v = x;
    let _ = (w.v, z);
}
fn b5() {
    let z = 1;
    let f = |x: &u32| *x;
    f(&z);
    let v: Vec<&u32> = vec![&z];
    let _w: Vec<Box<dyn Fn() -> u32 + '_>> = vec![Box::new(|| z)];
    let _ = v;
}
fn main() {
    needs(1)
}

static mut M: &'static u32 = &1;
static mut O: Option<&u32> = None;
const N: Option<&'static u32> = None;
const E: &[&str] = &[];
struct W(Cell<Option<&'static u32>>);
fn f1() {
    let x = 1;
    unsafe {
        M = &x; //~ E0597
    }
}
fn f2(x: &u32) {
    unsafe {
        O = Some(x); //~ ERROR
    }
}
fn g1() {
    let x = 1;
    let mut n = N;
    n = Some(&x);
    let _ = n;
}
fn g2(s: &str) {
    let mut e = E.to_vec();
    e.push(s);
    let mut v = E;
    let t = [s];
    v = &t;
    let _ = v;
}
fn g3(x: &u32) -> &u32 {
    unsafe { O.unwrap_or(x) }
}
