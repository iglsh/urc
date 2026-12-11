#![feature(core_intrinsics)]
#![allow(internal_features)]

// This function item is passed to the intrinsic, but runtime code must not
// compile or execute it. URC deliberately does not support inline assembly.
fn const_only(a: u64, b: u64) -> u64 {
    unsafe {
        core::arch::asm!("");
    }
    a - b
}
fn runtime(a: u64, b: u64) -> u64 {
    a + b
}
fn main() {
    let value = core::intrinsics::const_eval_select((40u64, 2u64), const_only, runtime);
    println!("runtime {value}");
}
