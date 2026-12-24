#![allow(dead_code, non_camel_case_types)]
use std::ops::Deref;
trait Num { const ZERO: u32; const BITS: u32; const MIN_POSITIVE: f64; const IS_ZST: bool; const MAX: u8; const LAYOUT: u32; const ALIGNMENT: usize; const MANTISSA_DIGITS: u32; }
impl Num for u32 { const ZERO: u32 = 77; const BITS: u32 = 5; const MIN_POSITIVE: f64 = 2.5; const IS_ZST: bool = true; const MAX: u8 = 3; const LAYOUT: u32 = 9; const ALIGNMENT: usize = 99; const MANTISSA_DIGITS: u32 = 1; }
impl Num for f64 { const ZERO: u32 = 78; const BITS: u32 = 6; const MIN_POSITIVE: f64 = 3.5; const IS_ZST: bool = true; const MAX: u8 = 4; const LAYOUT: u32 = 8; const ALIGNMENT: usize = 98; const MANTISSA_DIGITS: u32 = 2; }
fn all<T: Num>() { println!("{} {} {} {} {} {} {} {}", T::ZERO, T::BITS, T::MIN_POSITIVE, T::IS_ZST, T::MAX, T::LAYOUT, T::ALIGNMENT, T::MANTISSA_DIGITS); }
struct W<T>(T); impl<T: Num> W<T> { const A: [u8; 0] = []; const B: u32 = <T as Num>::BITS + T::ZERO; }
struct Vec<T>(T, u8); impl<T> Deref for Vec<T> { type Target = u8; fn deref(&self) -> &u8 { &self.1 } }
struct Arc<T>(T); impl<T> Deref for Arc<T> { type Target = str; fn deref(&self) -> &str { "mine" } } impl<T> Arc<T> { fn clone(&self) -> u8 { 5 } fn new(t: T) -> Self { Arc(t) } }
struct String(u8); impl Deref for String { type Target = [u8]; fn deref(&self) -> &[u8] { &[1, 2] } }
const fn size_of(x: u32) -> u32 { x + 1 } const SZ: u32 = size_of(4); const fn align_of<T>() -> usize { 1000 } const AL: usize = align_of::<u8>();
struct L; impl L { const fn len(&self) -> usize { 42 } const fn div_ceil(&self, _x: u32) -> u32 { 9 } const fn from_nanos(x: u64) -> u64 { x * 2 } const fn new_unchecked(x: u32) -> u32 { x + 100 } const fn as_ascii(&self) -> u8 { 1 } }
const LL: usize = L.len(); const DC: u32 = L.div_ceil(1); const FN: u64 = L::from_nanos(4); const NU: u32 = L::new_unchecked(1); const AA: u8 = L.as_ascii();
static ARR: [u8; L.len()] = [0; LL]; static ARR2: [u8; NU as usize + SZ as usize] = [1; 106];
trait Op { type Output; type Item; fn call(self) -> Self::Output; } impl<F: Fn(u8) -> u8> Op for F { type Output = std::string::String; type Item = (); fn call(self) -> std::string::String { format!("op{}", self(3)) } }
struct It; impl Op for It { type Output = char; type Item = i8; fn call(self) -> char { 'x' } } impl Iterator for It { type Item = u64; fn next(&mut self) -> Option<u64> { None } }
fn black_box(x: u32) -> u32 { x * 3 } fn swap(a: u32, b: u32) -> u32 { a - b } fn transmute<T>(_: T) -> &'static str { "no" } fn copy(a: u8) -> u8 { a + 1 } fn drop(a: u8) -> u8 { a + 2 }
struct Dr; impl Dr { fn drop(&self) -> u8 { 4 } fn poll(&self) -> u8 { 6 } } impl Drop for Dr { fn drop(&mut self) { println!("real drop"); } }
enum Poll { Pending(u8), Ready } impl Poll { const Q: u8 = 1; }
struct Layout; impl Layout { const LAYOUT: u8 = 9; const IS_ZST: u8 = 7; const ZERO: &'static str = "z"; const BITS: char = 'b'; }
fn main() {
  all::<u32>(); all::<f64>(); println!("{} {}", W::<u32>::B, W::<u32>::A.len());
  let v = Vec(1u64, 2); println!("{} {}", *v, v.count_ones()); let a = Arc::new(3u8); println!("{} {} {}", a.len(), a.clone(), &*a); println!("{}", String(1).len());
  println!("{SZ} {AL} {LL} {DC} {FN} {NU} {AA} {} {}", ARR.len(), ARR2.len());
  println!("{} {}", (|x: u8| x + 1).call(), It.call()); let z: <It as Op>::Item = -3; println!("{z}");
  println!("{} {} {} {} {}", black_box(2), swap(5, 3), transmute(1), copy(1), drop(1)); let d = Dr; println!("{} {}", Dr::drop(&d), d.poll());
  println!("{} {} {} {}", Layout::LAYOUT, Layout::IS_ZST, Layout::ZERO, Layout::BITS); if let Poll::Ready = Poll::Ready { println!("ready {}", Poll::Q); } let _ = Poll::Pending(1);
}
