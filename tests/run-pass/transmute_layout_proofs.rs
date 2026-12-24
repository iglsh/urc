#![feature(transmutability)]
#![allow(dead_code)]
use std::marker::PhantomData;
use std::mem::{Assume, MaybeUninit, TransmuteFrom};

fn bytes<T, B: TransmuteFrom<T, { Assume::SAFETY }>>() {}
fn value<B, T: TransmuteFrom<B, { Assume::SAFETY }>>() {}

#[repr(C)]
struct Slice<T> {
    offset: u32,
    len: u32,
    marker: PhantomData<T>,
}
#[repr(C)]
struct Package {
    name: Slice<String>,
    versions: [Slice<Box<u8>>; 2],
    extended: u8,
    padding: [u8; 7],
}
#[repr(u8)]
enum Tag {
    None = 0,
    File = 1,
    Map = 4,
}
#[repr(C)]
struct Version {
    tag: Tag,
    flag: bool,
    padding: [u8; 2],
    name: Slice<String>,
}
#[repr(C)]
union Number {
    int: u32,
    float: f32,
}
#[repr(transparent)]
struct Wrapper(Number);
#[repr(u8)]
enum Two {
    A = 0,
    B = 1,
}

fn main() {
    bytes::<Package, [u8; 32]>();
    value::<[u8; 32], Package>();
    bytes::<Version, [u8; 12]>();
    value::<[u8; 4], MaybeUninit<u32>>();
    value::<[bool; 4], [u8; 4]>();
    value::<[bool; 2], [Two; 2]>();
    value::<[Two; 2], [bool; 2]>();
    println!("proved");
}
