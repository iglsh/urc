use core::sync::atomic::{
    AtomicBool, AtomicU8, AtomicU16, AtomicU32, AtomicU64, AtomicUsize, Ordering,
};
unsafe extern "C" {
    fn printf(fmt: *const u8, ...) -> i32;
}
fn main() {
    let byte = AtomicU8::new(7);
    let half = AtomicU16::new(0x1234);
    let word = AtomicU32::new(0x89abcdef);
    let wide = AtomicU64::new(0x1234_5678_9abc_def0);
    let pointer = AtomicUsize::new(42);
    let flag = AtomicBool::new(true);
    unsafe {
        printf(
            "%u %u %u %llu %zu %u\n\0" as *const str as *const u8,
            byte.load(Ordering::Relaxed) as u32,
            half.load(Ordering::Acquire) as u32,
            word.load(Ordering::SeqCst),
            wide.load(Ordering::Relaxed),
            pointer.load(Ordering::Acquire),
            flag.load(Ordering::SeqCst) as u32,
        );
    }
}
