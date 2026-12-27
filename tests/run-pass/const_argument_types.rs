struct R<const A: i128, const B: i128>;
type N = R<{ -(1 << 95) }, { (1 << 95) - 1 }>;
impl<const A: i128, const B: i128> R<A, B> { const S: (i128, i128) = (A, B); fn new() -> Self { R } fn get(&self) -> (i128, i128) { (A, B) } }
fn f<const X: u64>() -> u64 { X }
fn main() { println!("{} {}", g(), std::mem::size_of::<Q>()); println!("{:?} {:?}", N::S, R::<{ 1 << 100 }, 3>::new().get()); println!("{}", f::<{ 1 << 40 }>()); let a: [u8; 1 << 3] = [0; { 1 << 3 }]; println!("{}", a.len()); }
fn g() -> u64 { f::<{ let mut x = 1; let mut i = 0; while i < 40 { x <<= 1; i += 1; } x }>() }
#[allow(dead_code)] struct Q { a: [u8; { let x = 200; x + 100 }], r: R<{ if 1i128 << 70 > 5 { 1 << 90 } else { 0 } }, { !0 }> }
