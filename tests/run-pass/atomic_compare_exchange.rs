use core::sync::atomic::*;
unsafe extern "C" {
    fn puts(value: *const u8) -> i32;
}

macro_rules! check {
    ($atomic:ty, $initial:expr, $new:expr) => {{
        let value = <$atomic>::new($initial);
        assert!(
            value.compare_exchange($initial, $new, Ordering::SeqCst, Ordering::SeqCst)
                == Ok($initial)
        );
        assert!(value.load(Ordering::Acquire) == $new);
        assert!(
            value.compare_exchange_weak($initial, $initial, Ordering::AcqRel, Ordering::Acquire)
                == Err($new)
        );
        loop {
            match value.compare_exchange_weak($new, $initial, Ordering::Release, Ordering::Relaxed)
            {
                Ok(old) => {
                    assert!(old == $new);
                    break;
                }
                Err(old) => assert!(old == $new),
            }
        }
        assert!(value.load(Ordering::Relaxed) == $initial);
        value.store($new, Ordering::SeqCst);
        assert!(value.load(Ordering::SeqCst) == $new);
    }};
}

fn main() {
    fence(Ordering::SeqCst);
    compiler_fence(Ordering::Acquire);
    check!(AtomicBool, false, true);
    check!(AtomicU8, 250, 255);
    check!(AtomicU16, 0xff00, 0xabcd);
    check!(AtomicU32, 0xf000_0000, 0x8765_4321);
    check!(AtomicU64, 0xf123_4567_89ab_cdef, 0x8765_4321_abcd_ef01);
    check!(AtomicUsize, 42, 77);
    check!(AtomicI8, -128, 127);
    check!(AtomicI16, -32768, 32767);
    check!(AtomicI32, i32::MIN, i32::MAX);
    check!(AtomicI64, i64::MIN, i64::MAX);
    unsafe {
        puts(b"atomic compare-exchange passed\0".as_ptr());
    }
}
