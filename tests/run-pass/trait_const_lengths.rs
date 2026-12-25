trait Tr { const N: usize = 1; const K: usize = Self::N * 10; fn arr() -> usize { Self::K } }
struct V<T>(T);
impl<T> Tr for V<T> { const N: usize = 5 + std::mem::size_of::<T>(); }
struct P; impl Tr for P {}
struct Q; impl Tr for Q { const N: usize = 3; }
struct W<const C: usize>; impl<const C: usize> W<C> { const D: usize = C * 2; const E: [u8; 2] = [Self::D as u8; 2]; }
impl W<100> { const S: usize = 77; }
fn main() {
    println!("{} {} {}", [0u8; V::<u32>::N].len(), [0u8; P::N].len(), [0u8; Q::N].len());
    println!("{} {} {}", [0u8; V::<u32>::K].len(), [0u8; P::K].len(), [0u8; Q::K].len());
    println!("{} {} {}", [0u8; <V<u8> as Tr>::K].len(), [0u8; <P as Tr>::K].len(), [0u8; <Q as Tr>::K].len());
    println!("{} {:?} {}", [0u8; W::<4>::D].len(), W::<9>::E, [0u8; W::<100>::S].len());
    println!("{} {}", V::<u64>::arr(), Q::arr());
}
