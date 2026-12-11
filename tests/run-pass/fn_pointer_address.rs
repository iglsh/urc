unsafe extern "C" {
    fn puts(value: *const u8) -> i32;
}
fn first(value: u32) -> u32 {
    value + 1
}
fn second(value: u32) -> u32 {
    value + 2
}
fn main() {
    let a = first as fn(u32) -> u32;
    let b = second as fn(u32) -> u32;
    assert!(core::ptr::fn_addr_eq(a, a));
    assert!(!core::ptr::fn_addr_eq(a, b));
    assert!(a(3) == 4 && b(3) == 5);
    unsafe {
        puts(b"function pointer addresses passed\0".as_ptr());
    }
}
