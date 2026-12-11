use std::alloc::{GlobalAlloc, Layout, System, alloc, alloc_zeroed, dealloc, realloc};

unsafe extern "C" {
    fn printf(format: *const u8, ...) -> i32;
}

struct Counting;
#[global_allocator]
static ALLOCATOR: Counting = Counting;
static mut ALLOCATIONS: u32 = 0;
static mut DEALLOCATIONS: u32 = 0;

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

fn main() {
    unsafe {
        let initial_allocations = ALLOCATIONS;
        let initial_deallocations = DEALLOCATIONS;
        let layout = Layout::from_size_align_unchecked(64, 64);
        let pointer = alloc(layout);
        assert!(!pointer.is_null());
        let aligned = pointer as usize % 64 == 0;
        *pointer = 42;
        let grown = realloc(pointer, layout, 128);
        assert!(!grown.is_null());
        let copied = *grown == 42 && grown as usize % 64 == 0;
        dealloc(grown, Layout::from_size_align_unchecked(128, 64));
        let zeroed = alloc_zeroed(layout);
        assert!(!zeroed.is_null());
        let clear = *zeroed == 0 && *zeroed.add(63) == 0;
        dealloc(zeroed, layout);
        printf(
            "%u %u %u %u %u\n\0" as *const str as *const u8,
            aligned as u32,
            copied as u32,
            clear as u32,
            ALLOCATIONS - initial_allocations,
            DEALLOCATIONS - initial_deallocations,
        );
    }
}
