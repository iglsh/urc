#![feature(transmutability)]

use std::mem::{size_of, Assume, TransmuteFrom};

#[repr(u8)]
#[derive(Clone, Copy)]
enum Encoding {
    Empty = 0,
    Raw = 1,
    Text = 3,
}

#[repr(u8)]
enum Zero {
    Zero = 0,
}

#[repr(C)]
struct Header {
    encoding: Encoding,
    marker: u8,
}

fn initialized<A, B: TransmuteFrom<A, { Assume::SAFETY }>>() {}

fn main() {
    initialized::<Header, [u8; size_of::<Header>()]>();
    initialized::<[Zero; size_of::<Header>()], Header>();
    assert_eq!(size_of::<Header>(), 2);
    let bytes: [u8; 2] = unsafe {
        std::mem::transmute(Header {
            encoding: Encoding::Text,
            marker: Encoding::Raw as u8,
        })
    };
    assert_eq!(bytes, [3, 1]);
}
