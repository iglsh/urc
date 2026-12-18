use std::mem::{MaybeUninit, align_of, size_of};

#[repr(C)]
struct Padded {
    byte: u8,
    word: u32,
}

#[repr(C, packed(2))]
struct Packed {
    byte: u8,
    word: u32,
}

#[repr(transparent)]
struct Buffer(MaybeUninit<[Packed; 2]>);

#[repr(C, align(16))]
struct Nested {
    header: Padded,
    payload: Buffer,
}

fn bytes(x: &[u8; size_of::<Nested>()]) -> &[u8; 32] {
    x
}

fn main() {
    println!(
        "{} {} {} {} {} {}",
        size_of::<Padded>(),
        align_of::<Padded>(),
        size_of::<Packed>(),
        align_of::<Packed>(),
        bytes(&[0; 32]).len(),
        align_of::<Nested>(),
    );
}
