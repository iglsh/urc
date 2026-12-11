use core::sync::atomic::*;
unsafe extern "C" {
    fn puts(value: *const u8) -> i32;
}

macro_rules! unsigned {
    ($atomic:ty, $max:expr) => {{
        let value = <$atomic>::new(1);
        assert!(value.fetch_add($max, Ordering::Relaxed) == 1);
        assert!(value.load(Ordering::Relaxed) == 0);
        assert!(value.fetch_sub(1, Ordering::AcqRel) == 0);
        assert!(value.fetch_and(0x55, Ordering::Acquire) == $max);
        assert!(value.fetch_or(0xaa, Ordering::Release) == 0x55);
        assert!(value.fetch_xor(0xff, Ordering::SeqCst) == 0xff);
        assert!(value.fetch_nand(0, Ordering::Relaxed) == 0);
        assert!(value.swap(0, Ordering::SeqCst) == $max);
        assert!(value.fetch_max($max, Ordering::Relaxed) == 0);
        assert!(value.fetch_min(1, Ordering::SeqCst) == $max);
        assert!(value.load(Ordering::Relaxed) == 1);
    }};
}
macro_rules! signed {
    ($atomic:ty, $min:expr, $max:expr) => {{
        let value = <$atomic>::new($min);
        assert!(value.fetch_max($max, Ordering::SeqCst) == $min);
        assert!(value.load(Ordering::Relaxed) == $max);
        assert!(value.fetch_min($min, Ordering::SeqCst) == $max);
        assert!(value.load(Ordering::Relaxed) == $min);
    }};
}
fn main() {
    unsigned!(AtomicU8, u8::MAX);
    unsigned!(AtomicU16, u16::MAX);
    unsigned!(AtomicU32, u32::MAX);
    unsigned!(AtomicU64, u64::MAX);
    unsigned!(AtomicUsize, usize::MAX);
    signed!(AtomicI8, i8::MIN, i8::MAX);
    signed!(AtomicI16, i16::MIN, i16::MAX);
    signed!(AtomicI32, i32::MIN, i32::MAX);
    signed!(AtomicI64, i64::MIN, i64::MAX);
    unsafe {
        puts(b"atomic read-modify-write passed\0".as_ptr());
    }
}
