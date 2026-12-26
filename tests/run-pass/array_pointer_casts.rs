// `&[T; N] as *const _` infers the element type.
#![allow(warnings)]
mod cast {
    fn take(_: *const std::ffi::c_void) {}
    pub fn main() {
        take(&[] as *const _);
        println!("ok");
    }
}
mod cast4 {
    pub fn main() {
        println!("{}", (&[] as *const u8).is_null());
    }
}
fn main() {
    cast::main();
    cast4::main();
}
