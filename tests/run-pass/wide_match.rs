use std::num::NonZeroU128;
fn f(x: u128) -> u8 { match x { 0 => 0, 1 => 1, 0x1_0000_0000_0000_0001 => 2, u128::MAX => 3, _ => 9 } }
fn g(x: i128) -> u8 { match x { -1 => 0, i128::MIN => 1, 7 => 2, 10..=20 => 4, _ => 9 } }
enum E { A(NonZeroU128, String), B, C(u64) }
struct D(&'static str);
impl Drop for D { fn drop(&mut self) { println!("drop {}", self.0) } }
enum W { A(NonZeroU128, D), B(D) }
fn main() {
    for x in [0, 1, 1 << 64, (1 << 64) + 1, u128::MAX, u64::MAX as u128] { print!("{} ", f(x)); }
    for x in [-1, i128::MIN, 7, 15, 0, 1 << 100, u64::MAX as i128, (7 << 64) + 7] { print!("{} ", g(x)); }
    println!();
    for e in [E::A(NonZeroU128::new(1 << 77).unwrap(), "x".repeat(3)), E::B, E::C(4)] {
        match e { E::A(n, s) => println!("{n} {s}"), E::B => println!("B"), E::C(c) => println!("{c}") }
    }
    drop([W::A(NonZeroU128::new(1 << 64).unwrap(), D("a")), W::B(D("b")), W::A(NonZeroU128::MIN, D("c"))]);
}
