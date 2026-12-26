// edition: 2024
struct D(&'static str);
impl Drop for D { fn drop(&mut self) { println!("  drop {}", self.0); } }
fn main() { { println!("1"); let a = [(D("a"), D("b")), (D("c"), D("d"))]; let [(x, _), _] = a; drop(x); println!("  x"); }
{ println!("2"); let a = [D("a"), D("b"), D("c"), D("d")]; if std::env::args().count() > 5 { let [_, y, ..] = a; drop(y); } }
{ println!("3"); let a = [D("a"), D("b"), D("c"), D("d")]; let [_, _y, ..] = a; }
{ println!("4"); let a = (D("a"), D("b"), D("c"), D("d")); let (_, _y, ..) = a; } }
