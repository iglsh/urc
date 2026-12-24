fn outline<F: FnOnce() -> R, R>(f: F) -> R { f() }
fn main(){ let p = 3usize; f::<2>(p); println!("{}", g(Some(1))); println!("{}", h(Some(3))); println!("{}", g(None)); println!("{}", h(None)); }
#[inline(always)]
fn f<const PAIRS: usize>(first_pair: usize) {
    let modes = |pair| [0, 1].map(|i| 2 * (first_pair + pair) + i);
    let ends = core::array::from_fn(|pair| modes(pair).map(|it| it as u8));
    let mut rates: [[i32; 2]; PAIRS] = core::array::from_fn(|pair| modes(pair).map(|it| (it as i16).into()));
    rates[0][0] += 1; show::<PAIRS>(ends, &rates);
}
fn show<const P: usize>(e: [[u8; 2]; P], r: &[[i32; 2]; P]) { println!("{e:?} {r:?}"); }
fn g(x: Option<u32>) -> u32 { let Some(v) = x else { if std::hint::black_box(true) { return 5 } else { return 1 } }; v }
fn h(x: Option<u32>) -> u32 { let Some(v) = x else { outline(|| match std::env::args().count() { 77 => std::process::abort(), _ => std::process::exit(0) }) }; v }
