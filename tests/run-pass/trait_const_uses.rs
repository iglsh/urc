trait Tr { const N: usize = 1; const B: bool = false; const C: char = 'a'; const I: i64 = -1; fn n(&self) -> usize { Self::N } }
struct V<T>(T);
impl<T> Tr for V<T> { const N: usize = 5 + std::mem::size_of::<T>(); const B: bool = true; }
struct Q; impl Tr for Q { const N: usize = 3; const C: char = 'q'; const I: i64 = -99; }
struct P; impl Tr for P {}
struct A<const X: usize>; impl<const X: usize> A<X> { fn x(&self) -> usize { X } }
#[repr(usize)] #[derive(Clone, Copy)] enum E { X = <Q as Tr>::N, Y = <V<u8> as Tr>::N, Z }
const T1: usize = if <V<u8> as Tr>::B { <V<u16> as Tr>::N } else { 0 };
static S: [i64; <Q as Tr>::N] = [<Q as Tr>::I; <Q as Tr>::N];
trait G<T> { const M: usize = 2; }
impl G<u8> for Q { const M: usize = 8; } impl G<u16> for Q { const M: usize = 16; } impl G<u32> for Q {}
mod inner { pub trait H { const HH: usize; } impl H for u8 { const HH: usize = 11; } impl<T> H for Vec<T> { const HH: usize = 12; } }
use inner::H;
fn pat(c: char) -> u8 { match c { Q::C => 1, P::C => 2, _ => 3 } }
fn pat2(c: usize) -> u8 { match c { <V<u32> as Tr>::N => 1, <Q as Tr>::N => 2, <P as Tr>::N..=2 => 4, _ => 3 } }
fn main() {
    println!("{} {} {}", [0u8; <Q as Tr>::N].len(), [0u8; <V<u8> as Tr>::N].len(), [0u8; <P as Tr>::N].len());
    println!("{} {}", A::<{ <Q as Tr>::N }>.x(), A::<{ <V<u64> as Tr>::N + 1 }>.x());
    println!("{} {} {}", E::X as usize, E::Y as usize, E::Z as usize);
    println!("{T1} {S:?}");
    println!("{} {} {}", [0u8; <Q as G<u8>>::M].len(), [0u8; <Q as G<u16>>::M].len(), [0u8; <Q as G<u32>>::M].len());
    println!("{} {} {}", [0u8; u8::HH].len(), [0u8; Vec::<u8>::HH].len(), [0u8; <Vec<i8> as H>::HH].len());
    println!("{} {} {}", pat('q'), pat('a'), pat('b'));
    println!("{} {} {} {}", pat2(9), pat2(3), pat2(1), pat2(5));
    println!("{} {}", V(1u8).n(), Q.n());
}
