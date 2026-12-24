struct A; impl A { fn m<T>(&self, t: T) -> &mut T { Box::leak(Box::new(t)) } fn s<T>(&self, t: T) -> &T { Box::leak(Box::new(t)) } }
fn w<R>(f: impl FnOnce(&mut A) -> R) -> R { f(&mut A) }
struct K<'a>(&'a u32);
fn go(x: Option<u32>, a: &mut A) -> u32 { let (r, _z) = w2(a, |t| match x { None => t.m(5u32), Some(v) => t.s(v) }); let k = K(r); *k.0 }
fn w2<'b, R>(a: &'b mut A, f: impl FnOnce(&'b mut A) -> R) -> (R, u8) { (f(a), 1) }
fn main(){ println!("{} {}", go(None, &mut A), go(Some(3), &mut A)); let q = match std::env::args().count() { 1 => &mut 5, _ => &6 }; println!("{q}"); let _ = w(|_| 1); }
