//! Constants that only fail for some types: where they are, not where they are used.
struct Small<const N: usize>;
impl<const N: usize> Small<N> {
    const OK: () = assert!(N > 3, "too small"); //~ E0080
    fn check() {
        let _ = Self::OK;
    }
}
fn four_bytes<T>() {
    const { assert!(size_of::<T>() == 4) } //~ E0080
}
fn main() {
    Small::<2>::check();
    Small::<4>::check();
    four_bytes::<u8>();
    four_bytes::<u32>();
}
