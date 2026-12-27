#[derive(Clone, Copy, Debug)] struct Dns(#[allow(dead_code)] u8);
const SIZES: [u32; 4] = [1, 2, 3, 4];
fn a() -> &'static [Dns] { &[Dns(3)][..] }
fn b() -> &'static [u32] { &SIZES[1..] }
fn c() -> &'static [&'static [u8]] { &[b"bun" as &[u8], b"node"][..] }
fn d() -> &'static [u8] { [1u8, 2, 3].as_slice() }
fn e() -> std::slice::Iter<'static, u8> { [1u8, 2, 3].iter() }
fn f() -> &'static u8 { [1u8, 2, 3].first().unwrap() }
fn g() -> &'static u32 { &SIZES[1..][0] }
fn scribble(n: u64) -> u64 { let a = [n; 64]; a.iter().sum() }
fn main() { let (a, b, c, d, e, f, g) = (a(), b(), c(), d(), e(), f(), g()); scribble(0x55555555);
  println!("{a:?} {b:?} {c:?} {d:?} {e:?} {f} {g}"); }
