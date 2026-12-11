use core::sync::atomic::{AtomicUsize, Ordering};
static CALLS: AtomicUsize = AtomicUsize::new(0);
fn pointer(input: &[u8]) -> *const () {
    CALLS.fetch_add(1, Ordering::SeqCst);
    input.as_ptr().cast()
}
fn barrier<T: ?Sized>(input: &T) {
    unsafe {
        core::arch::asm!("# {}", in(reg) core::ptr::from_ref::<T>(input).cast::<()>(), options(readonly, preserves_flags, nostack));
    }
}
fn main() {
    let mut data = [7u8; 16];
    data.fill(0);
    barrier(data.as_slice());
    let immutable = data.as_ptr();
    unsafe {
        core::arch::asm!("# {}", in(reg) pointer(&data), options(nostack, readonly, preserves_flags));
        core::arch::asm!("# {0}", in(reg) immutable, options(readonly, preserves_flags, nostack));
        core::arch::asm!("/* {value} */", value = in(reg) pointer(&data), options(nomem, nostack));
    }
    let closure = || unsafe {
        core::arch::asm!("# {}", in(reg) immutable, options(readonly, preserves_flags, nostack));
    };
    closure();
    let mut first = data.as_ptr();
    let mut second = first.wrapping_add(1);
    unsafe {
        core::arch::asm!("/*{0}{1}*/", inout(reg) first, inout(reg) second);
    }
    assert_eq!(first, data.as_ptr());
    assert_eq!(second, data.as_ptr().wrapping_add(1));
    println!(
        "{} {}",
        data.iter().all(|v| *v == 0),
        CALLS.load(Ordering::SeqCst)
    );
}
