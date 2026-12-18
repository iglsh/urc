#![feature(transmutability)]
use std::mem::TransmuteFrom;
#[repr(C)]
struct Padded(u8, u32);
#[repr(C)]
struct Bytes(u16, u16);
#[repr(C, packed)]
struct Packed(u8, u32);
#[repr(u8)]
enum One {
    Only = 1,
}
fn proof<A, B: TransmuteFrom<A>>() {}
fn main() {
    #[cfg(any(
        all(target_arch = "x86_64", any(target_os = "linux", target_os = "macos")),
        all(target_arch = "aarch64", target_os = "macos"),
    ))]
    {
        proof::<Bytes, [u8; 4]>();
        proof::<Packed, [u8; 5]>();
    }
    proof::<[u8; 1], bool>();
    proof::<[u8; 4], char>();
    proof::<Padded, [u8; 8]>();
    proof::<u32, u64>();
    proof::<[One; 4], char>();
}
