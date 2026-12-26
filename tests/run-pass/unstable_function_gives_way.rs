// `Read::read_buf` is unstable, so `<T>::read_buf` is another trait's.
use std::io::{self, Read};
pub struct S(&'static [u8]);
impl Read for &S {
    fn read(&mut self, b: &mut [u8]) -> io::Result<usize> {
        b[0] = self.0[0];
        Ok(1)
    }
}
trait Buf {
    fn put(&mut self, n: usize);
}
impl Buf for usize {
    fn put(&mut self, n: usize) {
        *self += n
    }
}
trait AsyncRead: Read {
    fn read_buf<B: Buf>(&mut self, b: &mut B) -> Result<usize, io::Error> {
        b.put(7);
        Ok(7)
    }
}
impl AsyncRead for &S {}
fn go<B: Buf>(s: &S, buf: &mut B) -> Result<usize, io::Error> {
    let _ = (&*s).read_buf(buf)?;
    <&S>::read_buf(&mut &*s, buf)
}
fn main() {
    let mut n = 0usize;
    println!("{:?}", go(&S(b"x"), &mut n));
    println!("{n}");
}
