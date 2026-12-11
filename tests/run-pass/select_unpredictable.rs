#![feature(core_intrinsics)]
#![allow(internal_features)]
unsafe extern "C" {
    fn puts(value: *const u8) -> i32;
}

fn main() {
    assert!(core::hint::select_unpredictable(true, 7u8, 8) == 7);
    assert!(core::hint::select_unpredictable(false, 7u64, 8) == 8);
    assert!(core::hint::select_unpredictable(false, 1.5f64, 2.5) == 2.5);
    let yes = [3u64; 40];
    let no = [9u64; 40];
    let first = unsafe { core::intrinsics::select_unpredictable(true, yes, no) };
    let second = unsafe { core::intrinsics::select_unpredictable(false, yes, no) };
    assert!(first[0] == 3 && first[39] == 3 && second[0] == 9 && second[39] == 9);
    unsafe {
        core::intrinsics::select_unpredictable(true, (), ());
    }
    unsafe {
        puts(b"unpredictable selection passed\0".as_ptr());
    }
}
