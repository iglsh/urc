//! Constants whose values aren't ones of their types.
use std::mem::transmute as t;
use std::num::NonZero;
#[derive(Clone, Copy)]
#[repr(u8)]
enum E {
    A = 1,
    B = 7,
}
enum Never {}
struct S {
    a: (u8, bool),
    e: Option<E>,
}
const A: bool = unsafe { t(3u8) }; //~ E0080
const B: char = unsafe { t(0xD800u32) }; //~ E0080
const C: E = unsafe { t(2u8) }; //~ E0080
const D: &u8 = unsafe { t(0usize) }; //~ E0080
const E1: &u16 = unsafe { t(8usize) }; //~ E0080
const F: NonZero<u8> = unsafe { t(0u8) }; //~ E0080
const G: S = unsafe { t([0u8, 9, 7]) }; //~ E0080
const H: [Option<bool>; 3] = unsafe { t([0u8, 1, 3]) }; //~ E0080
const I: fn() = unsafe { t(0usize) }; //~ E0080
const J: Option<fn()> = unsafe { t(0usize) };
const K: (S, Option<char>, &str, &[u8], &dyn Fn(), Option<Box<u8>>) = (S { a: (1, true), e: Some(E::B) }, None, "", &[], &|| {}, None);
const L: &[(); 5] = unsafe { t(8usize) };
const M: Never = unsafe { t(()) }; //~ E0080
const N: std::cmp::Ordering = std::cmp::Ordering::Less;
const O: Result<std::convert::Infallible, bool> = Err(true);
static P: Option<&'static E> = Some(&E::A);
fn main() {}
