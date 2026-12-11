unsafe extern "C" {
    fn printf(format: *const u8, ...) -> i32;
}

trait Show {
    fn show(&self);
}

struct Leaf(u32);

impl Drop for Leaf {
    fn drop(&mut self) {
        unsafe {
            printf("drop %u\n\0" as *const str as *const u8, self.0);
        }
    }
}

struct Pair {
    first: Leaf,
    second: Leaf,
}

impl Drop for Pair {
    fn drop(&mut self) {
        unsafe {
            printf("pair\n\0" as *const str as *const u8);
        }
    }
}

impl Show for Pair {
    fn show(&self) {
        unsafe {
            printf("show\n\0" as *const str as *const u8);
        }
    }
}

impl Show for u32 {
    fn show(&self) {}
}

fn main() {
    const LEAF_DROPS: bool = core::mem::needs_drop::<Leaf>();
    const EMPTY_DROPS: bool = core::mem::needs_drop::<[Leaf; 0]>();
    assert!(LEAF_DROPS && !EMPTY_DROPS);
    assert!(core::mem::needs_drop::<Option<Leaf>>());
    assert!(core::mem::needs_drop::<[Leaf; 3]>());
    assert!(!core::mem::needs_drop::<core::mem::ManuallyDrop<Leaf>>());
    assert!(!core::mem::needs_drop::<core::mem::MaybeUninit<Leaf>>());
    assert!(!core::mem::needs_drop::<(u32, &Leaf)>());
    let mut value = Pair {
        first: Leaf(1),
        second: Leaf(2),
    };
    let object: &dyn Show = &value;
    object.show();
    let raw: *mut dyn Show = &mut value;
    unsafe {
        core::ptr::drop_in_place(raw);
    }
    core::mem::forget(value);
    let mut leaf = Leaf(3);
    unsafe {
        core::ptr::drop_in_place(&mut leaf);
    }
    core::mem::forget(leaf);
    let mut trivial = 7u32;
    let raw: *mut dyn Show = &mut trivial;
    // A vtable for a type without a destructor contains a null drop pointer.
    unsafe {
        core::ptr::drop_in_place(raw);
    }
}
