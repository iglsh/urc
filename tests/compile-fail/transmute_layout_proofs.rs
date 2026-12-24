#![feature(transmutability)]
#![allow(dead_code)]
use std::mem::{Assume, MaybeUninit, TransmuteFrom};

fn proof<A, B: TransmuteFrom<A, { Assume::SAFETY }>>() {}

#[repr(u8)]
enum Sparse {
    A = 0,
    B = 2,
}
#[repr(C)]
struct Tagged {
    tag: Sparse,
    rest: [u8; 3],
}
#[repr(C)]
union Padded {
    small: u8,
    large: u32,
}
#[repr(C)]
struct Pointer(&'static u8);

fn main() {
    proof::<[u8; 4], Tagged>();
    proof::<[bool; 4], Tagged>();
    proof::<Padded, [u8; 4]>();
    proof::<MaybeUninit<u32>, u32>();
    proof::<Pointer, [u8; 8]>();
    proof::<[u8; 8], Pointer>();
}
