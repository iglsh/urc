#![feature(ptr_metadata)]

use core::mem::{align_of_val, size_of_val, transmute};
use core::mem::ManuallyDrop;
use core::sync::atomic::{AtomicUsize, Ordering};
static DROPPED: AtomicUsize = AtomicUsize::new(0);
#[repr(C)]
struct Header<T: ?Sized> {
    head: u64,
    tail: T,
}
#[repr(C, packed(2))]
struct Packed {
    head: u8,
    tail: [u32],
}
#[repr(C, packed(2))]
struct PackedArray {
    head: u8,
    tail: [u32; 3],
}
#[repr(align(32))]
struct Aligned(u32);
impl Drop for Aligned {
    fn drop(&mut self) { DROPPED.fetch_add(self.0 as usize, Ordering::SeqCst); }
}
trait Value {
    fn value(&self) -> u32;
}
impl Value for Aligned {
    fn value(&self) -> u32 {
        self.0
    }
}
fn main() {
    let value = Header {
        head: 7,
        tail: [1u8; 5],
    };
    let pointer: *const Header<[u8]> =
        unsafe { transmute((&value as *const _ as *const (), 5usize)) };
    assert_eq!(core::ptr::metadata(pointer), 5usize);
    println!(
        "bytes {} {}",
        size_of_val(unsafe { &*pointer }),
        align_of_val(unsafe { &*pointer })
    );
    let nested = Header {
        head: 7,
        tail: Header {
            head: 9,
            tail: [1u16; 3],
        },
    };
    let pointer: *const Header<Header<[u16]>> =
        unsafe { transmute((&nested as *const _ as *const (), 3usize)) };
    assert_eq!(core::ptr::metadata(pointer), 3usize);
    println!(
        "nested {} {}",
        size_of_val(unsafe { &*pointer }),
        align_of_val(unsafe { &*pointer })
    );
    let packed = PackedArray {
        head: 1,
        tail: [1u32; 3],
    };
    let pointer: *const Packed = unsafe { transmute((&packed as *const _ as *const (), 3usize)) };
    println!(
        "packed {} {}",
        size_of_val(unsafe { &*pointer }),
        align_of_val(unsafe { &*pointer })
    );
    let aligned = ManuallyDrop::new(Header {
        head: 1,
        tail: Aligned(19),
    });
    let object: &dyn Value = &aligned.tail;
    let (_, vtable): (*const (), *const ()) = unsafe { transmute(object) };
    let pointer: *const Header<dyn Value> =
        unsafe { transmute((&aligned as *const _ as *const (), vtable)) };
    let metadata = core::ptr::metadata(pointer);
    assert_eq!(metadata.size_of(), core::mem::size_of::<Aligned>());
    assert_eq!(metadata.align_of(), core::mem::align_of::<Aligned>());
    println!(
        "dynamic {} {} {}",
        size_of_val(unsafe { &*pointer }),
        align_of_val(unsafe { &*pointer }),
        unsafe { &(*pointer).tail }.value()
    );
    unsafe { core::ptr::drop_in_place(pointer as *mut Header<dyn Value>); }
    let nested = ManuallyDrop::new(Header { head: 3, tail: Header { head: 5, tail: Aligned(23) } });
    let object: &dyn Value = &nested.tail.tail;
    let (_, vtable): (*const (), *const ()) = unsafe { transmute(object) };
    let pointer: *mut Header<Header<dyn Value>> = unsafe { transmute((&nested as *const _ as *mut (), vtable)) };
    println!("nested dynamic {} {} {}", size_of_val(unsafe { &*pointer }), align_of_val(unsafe { &*pointer }), unsafe { &(*pointer).tail.tail }.value());
    unsafe { core::ptr::drop_in_place(pointer); }
    println!("dropped {}", DROPPED.load(Ordering::SeqCst));
}
