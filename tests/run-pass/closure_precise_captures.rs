struct D(&'static str); impl Drop for D { fn drop(&mut self) { println!("drop {}", self.0) } }
struct P { a: D, b: D, n: u32, t: (String, String) }
fn mk(a: &'static str, b: &'static str) -> P { P { a: D(a), b: D(b), n: 1, t: ("x".into(), "y".into()) } }
struct W<'a> { r: &'a mut P }
fn main() {
    { let p = mk("a1", "b1"); let c = move || { let _x = &p.a; println!("in"); }; c(); println!("{} still", p.b.0); drop(c); println!("closure gone"); }
    { let p = mk("a2", "b2"); let c = || { let x = p.a; println!("moved {}", x.0) }; c(); println!("rest {} {}", p.b.0, p.t.0); }
    { let mut p = mk("a3", "b3"); let mut c = || { p.n += 1; p.n }; let b = &p.b; println!("{} {}", c(), b.0); println!("{}", p.n); }
    { let mut p = mk("a4", "b4"); let w = W { r: &mut p }; let mut c = || { w.r.t.0.push('z'); w.r.n += 1 }; c(); c(); println!("{} {}", w.r.t.0, w.r.n); }
    { let p = Box::new(mk("a5", "b5")); let c = move || println!("{}", p.a.0); c(); println!("size {}", std::mem::size_of_val(&c)); }
    { let p = mk("a6", "b6"); let c = move || { let (s, _) = &p.t; s.len() }; println!("{} {}", c(), std::mem::size_of_val(&c)); println!("{}", p.n); }
    { let t = (D("t0"), D("t1")); let c = move || { let _a = t.1; }; println!("made"); c(); println!("called"); }
    { let r = &mk("a7", "b7"); let c = move || r.n; println!("{} {}", c(), std::mem::size_of_val(&c)); }
    { let o = Some((1u8, String::from("opt"))); let c = || if let Some((n, s)) = &o { println!("{n} {s}") }; c(); }
    { let p = mk("a8", "b8"); let c = || { let _ = p.a; let P { n, .. } = p; n }; println!("{}", c()); }
}
