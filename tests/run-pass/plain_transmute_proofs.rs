#![feature(transmutability)]
use std::mem::TransmuteFrom;

#[repr(u8)]
pub enum Zero {
    Only = 0,
}

fn proof<A, B: TransmuteFrom<A>>() {}
fn main() {
    proof::<[u8; 8], u64>();
    proof::<u64, [u8; 8]>();
    proof::<bool, [u8; 1]>();
    proof::<char, [u8; 4]>();
    proof::<[Zero; 1], bool>();
    proof::<[Zero; 4], char>();
    proof::<(), [u8; 0]>();
    proof::<[u8; 0], ()>();
    println!("proved");
}
