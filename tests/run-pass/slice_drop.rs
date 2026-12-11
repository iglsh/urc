use core::sync::atomic::{AtomicUsize, Ordering};
unsafe extern "C" {
    fn puts(value: *const u8) -> i32;
}
static ORDER: AtomicUsize = AtomicUsize::new(0);
fn mark(value: usize) {
    ORDER.store(
        ORDER.load(Ordering::Relaxed) * 10 + value,
        Ordering::Relaxed,
    );
}
#[repr(align(16))]
struct Item(usize);
impl Drop for Item {
    fn drop(&mut self) {
        mark(self.0);
    }
}
struct Zero;
impl Drop for Zero {
    fn drop(&mut self) {
        ORDER.fetch_add(1, Ordering::Relaxed);
    }
}
#[repr(C)]
struct Header<T: ?Sized> {
    prefix: Item,
    tail: T,
}
impl<T: ?Sized> Drop for Header<T> {
    fn drop(&mut self) {
        assert!(core::mem::size_of_val(&self.tail) == 32);
        mark(9);
    }
}
fn main() {
    let mut items = [Item(1), Item(2), Item(3)];
    unsafe {
        core::ptr::drop_in_place(&raw mut items);
    }
    core::mem::forget(items);
    assert!(ORDER.swap(0, Ordering::Relaxed) == 123);

    let mut items = [Item(1), Item(2), Item(3), Item(4), Item(5)];
    let slice: &mut [Item] = &mut items[1..4];
    unsafe {
        core::ptr::drop_in_place(slice as *mut [Item]);
    }
    core::mem::forget(items);
    assert!(ORDER.swap(0, Ordering::Relaxed) == 234);

    let mut nested = [[Item(1), Item(2)], [Item(3), Item(4)]];
    unsafe {
        core::ptr::drop_in_place(&raw mut nested);
    }
    core::mem::forget(nested);
    assert!(ORDER.swap(0, Ordering::Relaxed) == 1234);

    let mut zeros = [Zero, Zero, Zero, Zero];
    let slice: &mut [Zero] = &mut zeros;
    unsafe {
        core::ptr::drop_in_place(slice as *mut [Zero]);
    }
    core::mem::forget(zeros);
    assert!(ORDER.swap(0, Ordering::Relaxed) == 4);

    let mut empty: [Item; 0] = [];
    let slice: &mut [Item] = &mut empty;
    unsafe {
        core::ptr::drop_in_place(slice as *mut [Item]);
    }
    core::mem::forget(empty);
    assert!(ORDER.load(Ordering::Relaxed) == 0);

    let mut header = Header {
        prefix: Item(1),
        tail: [Item(2), Item(3)],
    };
    let wide: &mut Header<[Item]> = &mut header;
    unsafe {
        core::ptr::drop_in_place(wide as *mut Header<[Item]>);
    }
    core::mem::forget(header);
    assert!(ORDER.load(Ordering::Relaxed) == 9123);
    unsafe {
        puts(b"slice drops passed\0".as_ptr());
    }
}
