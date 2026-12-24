fn start(n: u32) -> u32 {
  let f = move || {
    #[derive(PartialEq, Debug)] enum St { On, Off } use St::*;
    let mut s = On; let mut k = 0;
    while s == On { if !full(n, k) { s = Off; } k += 1; } println!("{s:?}"); k };
  return f();
  fn full(a: u32, b: u32) -> bool { a > b }
}
fn b2() -> u32 { let g = || { use std::cmp::*; let _ = min(1, 2); helper() }; return g(); fn helper() -> u32 { 9 } }
fn b3() -> u32 { let g = || { use inner::*; one() + helper() }; return g(); fn helper() -> u32 { 9 } mod inner { pub fn one() -> u32 { 1 } } }
fn main(){ println!("{} {} {}", start(3), b2(), b3()); }
