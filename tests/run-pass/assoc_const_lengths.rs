struct F<T>(T);
impl F<u8> { const N: usize = 1; }
impl F<u16> { const N: usize = 2; }
struct G<T>(T);
trait D { const N: usize; }
impl D for G<u8> { const N: usize = 3; }
impl D for G<u16> { const N: usize = 4; }
trait U { const M: usize = 9; }
struct L<T: ?Sized>(T);
impl<T: ?Sized> U for L<T> {}
impl<T> L<T> { const M: usize = std::mem::size_of::<T>(); }
fn main() {
    println!("{}", [0u8; F::<u16>::N].len());
    println!("{}", [0u8; F::<u8>::N].len());
    println!("{}", [0u8; G::<u16>::N].len());
    println!("{}", [0u8; L::<u16>::M].len());
    println!("{}", [0u8; L::<[u16]>::M].len());
}
