#![allow(dead_code)]
#![feature(transmutability)]
use std::mem::{Assume, TransmuteFrom, size_of};

#[repr(u8)]
enum Zero { Zero = 0 }

struct Timeval { sec: i64, usec: i64 }
struct Usage { utime: Timeval, stime: Timeval, maxrss: u64, inblock: u64, oublock: u64 }

const fn len<T>() -> usize {
    assert!(size_of::<T>() <= 4096);
    size_of::<T>()
}
const fn proof<A, B: TransmuteFrom<A, { Assume::SAFETY }>>() {}
const _: () = proof::<[Zero; len::<Usage>()], Usage>();

fn main() {
    println!("{}", size_of::<Usage>());
}
