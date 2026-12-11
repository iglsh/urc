#![feature(allocator_api, fn_traits, unboxed_closures)]

static mut DROPS: u32 = 0;
struct Guard(u32);
impl Drop for Guard {
    fn drop(&mut self) {
        unsafe {
            DROPS += 10;
        }
    }
}
struct Callable {
    bias: u32,
    values: [u64; 4],
    guard: Box<Guard>,
}
impl Drop for Callable {
    fn drop(&mut self) {
        unsafe {
            DROPS += 1;
        }
    }
}
impl FnOnce<(u32, u32)> for Callable {
    type Output = u32;
    extern "rust-call" fn call_once(self, args: (u32, u32)) -> u32 {
        self.bias + self.values[3] as u32 + self.guard.0 + args.0 + args.1
    }
}
struct Empty;
impl Drop for Empty {
    fn drop(&mut self) {
        unsafe {
            DROPS += 100;
        }
    }
}
impl FnOnce<()> for Empty {
    type Output = u32;
    extern "rust-call" fn call_once(self, _: ()) -> u32 {
        42
    }
}

fn main() {
    let callback: Box<dyn FnOnce(u32, u32) -> u32> = Box::new(Callable {
        bias: 5,
        values: [2, 3, 5, 7],
        guard: Box::new(Guard(17)),
    });
    assert_eq!(callback(11, 13), 53);
    let drops = unsafe { DROPS };
    assert_eq!(drops, 11);

    let callback: Box<dyn FnOnce() -> u32> = Box::new(Empty);
    assert_eq!(callback(), 42);
    let drops = unsafe { DROPS };
    assert_eq!(drops, 111);

    // Fn and FnMut vtables also have their consuming FnOnce supertrait slot.
    let mut state = Box::new(0u32);
    let callback: Box<dyn FnMut(u32) -> u32> = Box::new(move |value| {
        *state += value;
        *state
    });
    assert_eq!(FnOnce::call_once(callback, (42,)), 42);
    let state = Box::new(40u32);
    let callback: Box<dyn Fn(u32) -> u32> = Box::new(move |value| *state + value);
    assert_eq!(FnOnce::call_once(callback, (2,)), 42);
    allocator::check();
    println!("custom once ok");
}

mod allocator {
    use std::alloc::{AllocError, Allocator, Global, Layout};
    use std::ptr::NonNull;
    static mut FREED: usize = 0;
    static mut DROPPED: usize = 0;
    struct Tagged(usize);
    impl Drop for Tagged {
        fn drop(&mut self) {
            let freed = unsafe { FREED };
            assert_eq!(freed, self.0);
            unsafe {
                DROPPED += self.0;
            }
        }
    }
    unsafe impl Allocator for Tagged {
        fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
            Global.allocate(layout)
        }
        unsafe fn deallocate(&self, pointer: NonNull<u8>, layout: Layout) {
            assert_eq!(layout.size(), std::mem::size_of::<usize>());
            unsafe {
                FREED += self.0;
                Global.deallocate(pointer, layout);
            }
        }
    }
    pub fn check() {
        // A nonzero-sized allocator makes Box<dyn FnOnce(), A> larger than a
        // wide pointer. Preserve it while consuming only the erased pointee.
        let state = Box::new(41u32);
        let callback: Box<dyn FnOnce() -> u32, Tagged> = Box::new_in(
            move || {
                let value = *state;
                drop(state);
                value + 1
            },
            Tagged(7),
        );
        assert_eq!(callback(), 42);
        let freed = unsafe { FREED };
        let dropped = unsafe { DROPPED };
        assert_eq!(freed, 7);
        assert_eq!(dropped, 7);
    }
}
