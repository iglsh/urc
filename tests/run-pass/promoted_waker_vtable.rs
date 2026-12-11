use std::task::{RawWaker, RawWakerVTable, Waker};

unsafe fn clone(data: *const ()) -> RawWaker {
    raw_waker(data)
}

unsafe fn noop(_: *const ()) {}

fn raw_waker(data: *const ()) -> RawWaker {
    RawWaker::new(data, &RawWakerVTable::new(clone, noop, noop, noop))
}

#[inline(never)]
fn make_waker() -> Waker {
    // The data pointer is carried through the vtable without being dereferenced.
    unsafe { Waker::from_raw(raw_waker(1usize as *const ())) }
}

#[inline(never)]
fn overwrite_stack() {
    core::hint::black_box([0usize; 128]);
}

fn main() {
    let waker = make_waker();
    overwrite_stack();
    let cloned = waker.clone();
    assert_eq!(cloned.data() as usize, 1);
    println!("waker promotion ok");
}
