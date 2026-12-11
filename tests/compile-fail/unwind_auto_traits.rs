fn unwind<T: std::panic::UnwindSafe>(_: T) {}
fn ref_unwind<T: std::panic::RefUnwindSafe>(_: T) {}
fn main() {
    let mut value = 0;
    unwind(&mut value);
    ref_unwind(core::cell::UnsafeCell::new(0));
}
