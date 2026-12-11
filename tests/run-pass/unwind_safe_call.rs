unsafe extern "C" {
    fn puts(value: *const u8) -> i32;
}

fn invoke<F: FnOnce() -> usize>(f: F) -> usize {
    f()
}
fn number() -> usize {
    13
}

struct Guard(*mut u32);
impl Drop for Guard {
    fn drop(&mut self) {
        unsafe {
            *self.0 += 1;
        }
    }
}

fn main() {
    let owned = Box::new(29usize);
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || *owned + 1));
    match result {
        Ok(value) => assert!(value == 30),
        Err(_) => panic!("unexpected panic"),
    }
    let mut count = 3;
    assert!(
        invoke(std::panic::AssertUnwindSafe(|| {
            count += 4;
            count
        })) == 7
    );
    assert!(count == 7);
    assert!(invoke(std::panic::AssertUnwindSafe(number)) == 13);
    let mut drops = 0;
    let guard = Guard(&mut drops);
    assert!(
        invoke(std::panic::AssertUnwindSafe(move || {
            std::hint::black_box(&guard);
            19
        })) == 19
    );
    assert!(drops == 1);
    unsafe {
        puts(b"unwind safe calls passed\0".as_ptr());
    }
}
