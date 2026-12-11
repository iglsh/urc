// Declaration order must not make the forwarding call select Erased again.
trait Erased {
    fn value(&self) -> u32;
}
trait Typed {
    fn value(&self) -> u32 {
        42
    }
}
impl<P: Typed> Erased for P {
    fn value(&self) -> u32 {
        P::value(self)
    }
}
struct Parser;
impl Typed for Parser {}
fn convert<D: From<u32> + From<u64>>(small: u32, large: u64) -> (D, D) {
    (D::from(small), D::from(large))
}
fn main() {
    let (a, b) = convert::<u128>(7, 11);
    assert_eq!(a + b, 18);
    assert_eq!(Erased::value(&Parser), 42);
    println!("forward ok");
}
