// edition: 2018
struct D(&'static str); impl Drop for D { fn drop(&mut self) { println!("drop {}", self.0) } }
struct P { a: D, b: D, n: u32 }
fn main() {
    let p = P { a: D("a"), b: D("b"), n: 1 };
    let c = move || { let _x = &p.a; p.n };
    println!("{} {}", c(), std::mem::size_of_val(&c));
    drop(c); println!("gone");
    let q = P { a: D("qa"), b: D("qb"), n: 1 };
    let c = || { let x = q.a; x.0 }; println!("{}", c()); println!("end");
    let t = (D("t0"), D("t1")); { let c = move || { let _ = &t; }; c(); } println!("done");
    let u = D("u"); { let _c = move || { let _ = u; }; } println!("u gone");
}
