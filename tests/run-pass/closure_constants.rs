use core::cell::Cell;
unsafe extern "C" {
    fn puts(value: *const u8) -> i32;
}
static CALLBACK: fn(u64) -> u64 = |value| value + 7;
const FUNCTIONS: [fn(i32) -> i32; 2] = [|value| value * 3, |value| value - 2];
const fn constructor() -> fn(u32) -> u32 {
    |value| value.rotate_left(7)
}
static CONSTRUCTED: fn(u32) -> u32 = constructor();
std::thread_local! {
    static COUNTER: Cell<usize> = const { Cell::new(3) };
}
fn main() {
    core::hint::spin_loop();
    assert!(CALLBACK(5) == 12);
    assert!(FUNCTIONS[0](4) == 12 && FUNCTIONS[1](4) == 2);
    assert!(CONSTRUCTED(5) == 640);
    COUNTER.with(|value| {
        assert!(value.get() == 3);
        value.set(7);
        COUNTER.with(|again| assert!(again.get() == 7));
    });
    COUNTER.with(|value| assert!(value.get() == 7));
    unsafe {
        puts(b"closure constants passed\0".as_ptr());
    }
}
