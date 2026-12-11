use core::ptr::NonNull;
struct Identifier(NonNull<u8>);
impl Identifier {
    const EMPTY: Self = {
        const HEAD: NonNull<u8> = unsafe { NonNull::new_unchecked(!0usize as *mut u8) };
        Self(HEAD)
    };
}
struct Inferred<T>(Option<T>);
impl<T> Inferred<T> {
    const INIT: Self = Self(None);
}
const EMPTY: Inferred<u32> = Inferred::INIT;
fn main() {
    assert!(EMPTY.0.is_none());
    let value = Identifier::EMPTY;
    println!("nonnull {}", value.0.as_ptr() as usize == usize::MAX);
    println!("power {}", std::hint::black_box(3u32).pow(4));
}
