#![feature(const_trait_impl, const_cmp)]
use core::any::TypeId;
unsafe extern "C" {
    fn puts(value: *const u8) -> i32;
}
const SAME: bool = TypeId::of::<u32>() == TypeId::of::<u32>();
const DIFFERENT: bool = TypeId::of::<u32>() == TypeId::of::<i32>();
const EMPTY: bool = TypeId::of::<()>() == TypeId::of::<()>();
const NONEMPTY: bool = TypeId::of::<u8>() == TypeId::of::<()>();
const trait Value {
    fn value(&self) -> usize;
}
struct Number(usize);
const impl Value for Number {
    fn value(&self) -> usize {
        self.0 * 3 + 1
    }
}
const VALUE: usize = Number(7).value();
fn main() {
    assert!(SAME && !DIFFERENT && EMPTY && !NONEMPTY);
    assert!(VALUE == 22 && Number(2).value() == 7);
    // Formatting a slice now uses the const IsUnit implementation in core.
    assert!(format!("{:?}", [(), ()].as_slice()) == "[(), ()]");
    unsafe {
        puts(b"const trait calls passed\0".as_ptr());
    }
}
