trait Pixel {
    type Channel;
}
struct Red;
impl Pixel for Red {
    type Channel = u8;
}
struct Buffer<P, C>(P, C);
impl<P: Pixel> Buffer<P, Vec<P::Channel>> {
    fn new(pixel: P) -> Self {
        Self(pixel, Vec::new())
    }
}
type RedBuffer = Buffer<Red, Vec<u8>>;
fn main() {
    let v = RedBuffer::new(Red);
    assert!(v.1.is_empty());
}
