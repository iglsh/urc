struct Diag {
    n: u32,
}
impl Diag {
    fn msg(&mut self, s: &str) {
        self.n += s.len() as u32
    }
}
trait Di<'a> {
    fn into(self, l: &'a u32) -> u32;
}
struct Dec<F: FnOnce(&mut Diag)>(pub F);
impl<'a, F: FnOnce(&mut Diag)> Di<'a> for Dec<F> {
    fn into(self, l: &'a u32) -> u32 {
        let mut d = Diag { n: *l };
        (self.0)(&mut d);
        d.n
    }
}
fn emit(k: u8, d: impl for<'a> Di<'a>) -> u32 {
    d.into(&5) + k as u32
}
fn main() {
    println!(
        "{}",
        emit(
            1,
            Dec(|l| {
                l.msg("abc");
            })
        )
    );
    let d = Dec(|l| l.msg("q"));
    println!("{}", emit(2, d));
}
