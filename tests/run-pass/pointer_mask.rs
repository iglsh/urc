#![feature(ptr_mask, core_intrinsics)]
#![allow(internal_features)]

fn main() {
    #[repr(align(16))]
    struct Aligned([u32; 4]);
    let mut values = Aligned([10, 20, 30, 40]);
    let pointer = values.0.as_mut_ptr();
    let tagged = pointer.map_addr(|addr| addr | 3);
    let untagged = tagged.mask(!3);
    assert!(untagged == pointer);
    unsafe {
        assert!(*untagged == 10);
        *untagged.add(1) = 99;
        assert!(*core::intrinsics::ptr_mask(tagged, !3).add(1) == 99);
    }
    let slice: *mut [u32] = core::ptr::slice_from_raw_parts_mut(tagged, 4);
    let clean = slice.mask(!3);
    assert!(clean.len() == 4);
    assert!(unsafe { &*clean } == [10, 99, 30, 40]);
}
