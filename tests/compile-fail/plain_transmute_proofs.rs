#![feature(f16, f128, transmutability)]
use std::mem::TransmuteFrom;
#[repr(C)]
struct Padded(u8, u32);
#[repr(C)]
struct Bytes(u16, u16);
#[repr(transparent)]
struct HalfBits(u16);
#[repr(C, packed)]
struct Packed(u8, u32);
#[repr(u8)]
enum One {
    Only = 1,
}
fn proof<A, B: TransmuteFrom<A>>() {}
fn main() {
    proof::<f16, [u8; 2]>();
    proof::<[u8; 2], f16>();
    proof::<f128, [u8; 16]>();
    proof::<[u8; 16], f128>();
    #[cfg(any(
        all(target_arch = "x86_64", any(target_os = "linux", target_os = "macos")),
        all(target_arch = "aarch64", target_os = "macos"),
    ))]
    {
        proof::<Bytes, [u8; 4]>();
        proof::<HalfBits, [u8; 2]>();
        proof::<Packed, [u8; 5]>();
    }
    proof::<[u8; 1], bool>();
    proof::<[u8; 4], char>();
    proof::<Padded, [u8; 8]>();
    proof::<u32, u64>();
    proof::<[One; 4], char>();
}

#[cfg(any(
    all(target_arch = "x86_64", any(target_os = "linux", target_os = "macos")),
    all(target_arch = "aarch64", target_os = "macos"),
))]
fn destination_proofs() {
    use std::mem::{Assume, MaybeUninit};

    #[repr(u8)]
    enum Zero {
        Zero = 0,
    }

    #[repr(C)]
    struct Flag {
        tag: bool,
        value: u32,
    }

    #[repr(C)]
    struct Storage {
        bytes: [u8; 3],
        reserved: MaybeUninit<[u8; 5]>,
    }

    struct Reference(&'static u64, u64);

    struct Uniform(u64, u64);

    fn with_safety<A, B: TransmuteFrom<A, { Assume::SAFETY }>>() {}
    fn without_safety<A, B: TransmuteFrom<A, { Assume::NOTHING }>>() {}

    with_safety::<[Zero; 8], Flag>();
    with_safety::<[u8; 8], Storage>();
    with_safety::<[u8; 8], Flag>(); // Arbitrary bytes cannot initialize bool.
    with_safety::<[u8; 2], Storage>(); // The initialized prefix is larger.
    without_safety::<[u8; 8], Storage>();
    with_safety::<[Zero; 16], Reference>();
    with_safety::<[Zero; 8], Uniform>();
}
