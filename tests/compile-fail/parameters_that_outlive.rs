//! What type parameters have to outlive, by what functions say of them.
use std::any::Any;
use std::fmt::{Debug, Display};
struct Holder<'a, T> {
    r: &'a T,
}
struct Own<T: 'static>(T);
struct Bx<'a> {
    f: Box<dyn Debug + 'a>,
}
fn a1<T: Debug>(t: T) -> Box<dyn Debug> {
    Box::new(t) //~ E0310
}
fn a2<T: Debug + 'static>(t: T) -> Box<dyn Debug> {
    Box::new(t)
}
fn a3<'a, T: Debug + 'a>(t: T) -> Box<dyn Debug + 'a> {
    Box::new(t)
}
fn a4<'a, T: Debug>(t: T) -> Box<dyn Debug + 'a> {
    Box::new(t) //~ E0309
}
fn a5<'a, T: Debug>(t: &'a T) -> Box<dyn Debug + 'a> {
    Box::new(t)
}
fn a6<T: Send>(t: T) {
    std::thread::spawn(move || { //~ E0310
        let _t = t;
    });
}
fn a7<T: Send + 'static>(t: T) {
    std::thread::spawn(move || {
        let _t = t;
    });
}
fn a8<T: Debug>(t: T) {
    let b: Box<dyn Debug> = Box::new(t);
    println!("{:?}", b);
}
fn a9<'a, T>(h: Holder<'a, T>) -> &'a dyn Any
where
    T: Any,
{
    h.r
}
fn b1<'a, T: Debug>(h: Holder<'a, T>) -> &'a dyn Debug {
    h.r
}
fn b2<'a, 'b, T: Debug>(h: Holder<'b, T>, x: &'a i32) -> Box<dyn Debug + 'a> {
    Box::new(h.r) //~ ERROR
}
fn b3<T: Debug>(o: Own<T>) -> Box<dyn Debug> {
    Box::new(o.0)
}
fn b4<'a, I: Iterator<Item = u8> + 'a>(i: I) -> Box<dyn Iterator<Item = u8> + 'a> {
    Box::new(i.map(|x| x + 1))
}
fn b5<I: Iterator<Item = u8>>(i: I) -> Box<dyn Iterator<Item = u8>> {
    Box::new(i.map(|x| x + 1)) //~ E0310
}
fn b6<'a, F>(f: F) -> Box<dyn Fn(i32) -> i32 + 'a>
where
    F: Fn(i32) -> i32 + 'a,
{
    Box::new(move |x| f(f(x)))
}
fn b7<F>(f: F) -> Box<dyn Fn(i32) -> i32>
where
    F: Fn(i32) -> i32,
{
    Box::new(move |x| f(f(x))) //~ E0310
}
fn b8<'a, T: Debug>(t: &'a [T]) -> Vec<Box<dyn Debug + 'a>> {
    t.iter()
        .map(|x| Box::new(x) as Box<dyn Debug + 'a>)
        .collect()
}
fn need<T: 'static>(t: T) {}
fn need_a<'a, T: 'a>(t: T, x: &'a i32) -> &'a i32 {
    x
}
fn b9<T>(t: T) {
    need(t) //~ E0310
}
fn c1<T>(t: Vec<T>) {
    need(t) //~ E0310
}
fn c2<'a, T>(t: T, x: &'a i32) -> &'a i32 {
    need_a(t, x) //~ E0309
}
fn c3<T>(t: T, x: &i32) {
    need_a(t, x);
}
fn c4<T>(t: T) {
    need_a(t, &1);
}
struct G<T> {
    t: T,
    l: Vec<Box<dyn Fn() -> i32>>,
}
impl<T: Clone + Display> G<T> {
    fn c5(&mut self) {
        let t = self.t.clone();
        self.l.push(Box::new(move || t.to_string().len() as i32)); //~ E0310
    }
}
impl<T: Clone + Display + 'static> G<T> {
    fn c6(&mut self) {
        let t = self.t.clone();
        self.l.push(Box::new(move || t.to_string().len() as i32));
    }
}
impl<'a> Bx<'a> {
    fn c7<T: Debug>(t: T) -> Bx<'a> {
        Bx { f: Box::new(t) } //~ E0309
    }
    fn c8<T: Debug + 'a>(t: T) -> Self {
        Bx { f: Box::new(t) }
    }
}
trait Tr {
    fn c9(self) -> Box<dyn Debug>
    where
        Self: Debug + Sized,
    {
        Box::new(self) //~ E0310
    }
}
trait Tr2: 'static {
    fn d1(self) -> Box<dyn Debug>
    where
        Self: Debug + Sized,
    {
        Box::new(self)
    }
}
fn d2<T: Tr2 + Debug>(t: T) -> Box<dyn Debug> {
    Box::new(t)
}
fn d3(t: impl Debug) -> Box<dyn Debug> {
    Box::new(t) //~ E0310
}
fn d4(t: impl Debug + 'static) -> Box<dyn Debug> {
    Box::new(t)
}
fn d5<T: Debug + Any>(t: T) -> Box<dyn Debug> {
    Box::new(t)
}
fn main() {}
