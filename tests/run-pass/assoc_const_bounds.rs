use std::mem;
struct Layout<T: ?Sized>(T);
trait Un { const SIZE: usize = usize::MAX; const ALIGN: usize = 7; fn name() -> &'static str { "unsized" } }
impl<T: ?Sized> Un for Layout<T> {}
impl<T> Layout<T> { const SIZE: usize = mem::size_of::<T>(); const ALIGN: usize = mem::align_of::<T>(); fn name() -> &'static str { "sized" } }
struct Show<T>(T);
trait No { const YES: bool = false; fn yes(&self) -> bool { false } }
impl<T> No for Show<T> {}
impl<T: Copy> Show<T> { const YES: bool = true; }
fn main() {
    println!("{} {}", Layout::<u32>::SIZE, Layout::<[u8]>::SIZE);
    println!("{} {}", Layout::<u32>::ALIGN, Layout::<str>::ALIGN);
    println!("{} {}", Layout::<u32>::name(), Layout::<str>::name());
    println!("{} {}", Show::<u32>::YES, Show::<String>::YES);
    println!("{}", Show(0).yes());
}
