use std::alloc::{GlobalAlloc, Layout, System};

struct Counting;
#[global_allocator]
static ALLOCATOR: Counting = Counting;
static mut ALLOCATIONS: usize = 0;
static mut DEALLOCATIONS: usize = 0;
static mut DROPS: usize = 0;

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe {
            ALLOCATIONS += 1;
            System.alloc(layout)
        }
    }
    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        unsafe {
            DEALLOCATIONS += 1;
            System.dealloc(pointer, layout)
        }
    }
}

struct Guard(u32);
impl Drop for Guard {
    fn drop(&mut self) {
        unsafe {
            DROPS += 1;
        }
    }
}
fn counters() -> (usize, usize, usize) {
    unsafe { (ALLOCATIONS, DEALLOCATIONS, DROPS) }
}
fn check(before: (usize, usize, usize), allocations: usize, drops: usize) {
    let after = counters();
    assert_eq!(after.0 - before.0, allocations);
    assert_eq!(after.1 - before.1, allocations);
    assert_eq!(after.2 - before.2, drops);
}

fn early() -> u32 {
    let boxed = Box::new(Guard(42));
    let moved = *boxed;
    let value = moved.0;
    drop(moved);
    return value;
}

fn main() {
    let before = counters();
    let guard = Box::new(Guard(41));
    let once: Box<dyn FnOnce() -> u32> = Box::new(move || {
        let value = guard.0;
        drop(guard);
        value + 1
    });
    assert_eq!(once(), 42);
    check(before, 2, 1);

    // A closure that only borrows its captures must still destroy them when
    // called through FnOnce, after its body returns.
    let before = counters();
    let guard = Box::new(Guard(42));
    let borrowed: Box<dyn FnOnce() -> u32> = Box::new(move || guard.0);
    assert_eq!(borrowed(), 42);
    check(before, 2, 1);

    let before = counters();
    let guard = Box::new(Guard(7));
    let uncalled: Box<dyn FnOnce() -> u32> = Box::new(move || guard.0);
    drop(uncalled);
    check(before, 2, 1);

    // Move a value and part of a tuple out of a box. Its allocation must be
    // freed even though the moved contents must not be destroyed there.
    let before = counters();
    {
        let value = Box::new(Guard(8));
        let moved = *value;
        assert_eq!(moved.0, 8);
        drop(moved);
    }
    check(before, 1, 1);

    let before = counters();
    {
        let pair = Box::new((Guard(1), Guard(2)));
        let first = pair.0;
        drop(first);
    }
    check(before, 1, 2);

    let before = counters();
    let first = Box::new(Guard(1));
    let second = Box::new(Guard(2));
    let partial: Box<dyn FnOnce() -> u32> = Box::new(move || {
        drop(first);
        second.0
    });
    assert_eq!(partial(), 2);
    check(before, 3, 2);

    for take in [false, true] {
        let before = counters();
        {
            let boxed = Box::new(Guard(42));
            if std::hint::black_box(take) {
                let moved = *boxed;
                drop(moved);
            }
        }
        check(before, 1, 1);
    }
    let before = counters();
    assert_eq!(early(), 42);
    check(before, 1, 1);

    let before = counters();
    let empty: Box<dyn FnOnce() -> u32> = Box::new(|| 42);
    assert_eq!(empty(), 42);
    check(before, 0, 0);
    println!("box cleanup ok");
}
