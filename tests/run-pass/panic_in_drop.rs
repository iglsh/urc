struct D(&'static str);
impl Drop for D {
    fn drop(&mut self) {
        println!("drop {}", self.0);
    }
}
struct B(&'static str);
impl Drop for B {
    fn drop(&mut self) {
        println!("boom {}", self.0);
        panic!("in drop {}", self.0)
    }
}
struct St(D, B, D);
fn a() {
    let _s = (D("f0"), B("f1"), D("f2"), D("f3"));
}
fn b() {
    let _s = St(D("g0"), B("g1"), D("g2"));
}
fn c() {
    let _s = vec![(D("h0"), B("h1"), D("h2"))];
}
fn d() {
    drop((D("i0"), B("i1"), D("i2")))
}
fn main() {
    std::panic::set_hook(Box::new(|_| ()));
    let _ = std::panic::catch_unwind(a);
    let _ = std::panic::catch_unwind(b);
    let _ = std::panic::catch_unwind(c);
    let _ = std::panic::catch_unwind(d);
}
