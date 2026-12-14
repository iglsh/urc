#![feature(transmutability)]
use std::mem::TransmuteFrom;
#[repr(C)]
struct Padded(u8, u32);
#[repr(u8)]
enum One {
    Only = 1,
}
fn proof<A, B: TransmuteFrom<A>>() {}
fn main() {
    proof::<[u8; 1], bool>();
    proof::<[u8; 4], char>();
    proof::<Padded, [u8; 8]>();
    proof::<u32, u64>();
    proof::<[One; 4], char>();
}
