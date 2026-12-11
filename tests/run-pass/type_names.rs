#![feature(const_type_name)]
use core::any::type_name;
unsafe extern "C" {
    fn puts(value: *const u8) -> i32;
}
struct Wrapper<T, const N: usize>([T; N]);
const INTEGER: &str = type_name::<u64>();
const ARRAY: &str = type_name::<Wrapper<u8, 3>>();
const fn first_byte<T>() -> u8 {
    type_name::<T>().as_bytes()[0]
}
fn check<T>(expected: &str) {
    assert!(type_name::<T>() == expected);
}
fn main() {
    assert!(INTEGER == "u64");
    assert!(ARRAY == "type_names::Wrapper<u8, 3>");
    assert!(const { first_byte::<u32>() } == b'u');
    check::<bool>("bool");
    check::<()>("()");
    check::<&str>("&str");
    check::<&mut [u8]>("&mut [u8]");
    check::<(u8, i64)>("(u8, i64)");
    check::<[u16; 3]>("[u16; 3]");
    check::<*const u8>("*const u8");
    check::<*mut u8>("*mut u8");
    check::<unsafe extern "C" fn(u32) -> u64>("unsafe extern \"C\" fn(u32) -> u64");
    check::<Wrapper<u16, 7>>("type_names::Wrapper<u16, 7>");
    type Alias = Wrapper<u8, 3>;
    assert!(type_name::<Alias>() == ARRAY);
    unsafe {
        puts(b"type names passed\0".as_ptr());
    }
}
