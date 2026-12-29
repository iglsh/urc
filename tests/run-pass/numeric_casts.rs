// Casts between numbers, negation and constants of floats.
use std::hint::black_box as bb;

struct Item {
    _a: [u8; 24],
    x: f64,
}

fn at(items: &[Item; 5], i: usize, j: usize) -> f64 {
    items[i].x - items[j].x
}

fn f32_i8(x: f32) -> i8 {
    x as i8
}
fn i8_f32(x: i8) -> f32 {
    x as f32
}
fn f32_i16(x: f32) -> i16 {
    x as i16
}
fn i16_f32(x: i16) -> f32 {
    x as f32
}
fn f32_i32(x: f32) -> i32 {
    x as i32
}
fn i32_f32(x: i32) -> f32 {
    x as f32
}
fn f32_i64(x: f32) -> i64 {
    x as i64
}
fn i64_f32(x: i64) -> f32 {
    x as f32
}
fn f32_isize(x: f32) -> isize {
    x as isize
}
fn isize_f32(x: isize) -> f32 {
    x as f32
}
fn f32_u8(x: f32) -> u8 {
    x as u8
}
fn u8_f32(x: u8) -> f32 {
    x as f32
}
fn f32_u16(x: f32) -> u16 {
    x as u16
}
fn u16_f32(x: u16) -> f32 {
    x as f32
}
fn f32_u32(x: f32) -> u32 {
    x as u32
}
fn u32_f32(x: u32) -> f32 {
    x as f32
}
fn f32_u64(x: f32) -> u64 {
    x as u64
}
fn u64_f32(x: u64) -> f32 {
    x as f32
}
fn f32_usize(x: f32) -> usize {
    x as usize
}
fn usize_f32(x: usize) -> f32 {
    x as f32
}
fn f32_i128(x: f32) -> i128 {
    x as i128
}
fn i128_f32(x: i128) -> f32 {
    x as f32
}
fn f32_u128(x: f32) -> u128 {
    x as u128
}
fn u128_f32(x: u128) -> f32 {
    x as f32
}
fn f64_i8(x: f64) -> i8 {
    x as i8
}
fn i8_f64(x: i8) -> f64 {
    x as f64
}
fn f64_i16(x: f64) -> i16 {
    x as i16
}
fn i16_f64(x: i16) -> f64 {
    x as f64
}
fn f64_i32(x: f64) -> i32 {
    x as i32
}
fn i32_f64(x: i32) -> f64 {
    x as f64
}
fn f64_i64(x: f64) -> i64 {
    x as i64
}
fn i64_f64(x: i64) -> f64 {
    x as f64
}
fn f64_isize(x: f64) -> isize {
    x as isize
}
fn isize_f64(x: isize) -> f64 {
    x as f64
}
fn f64_u8(x: f64) -> u8 {
    x as u8
}
fn u8_f64(x: u8) -> f64 {
    x as f64
}
fn f64_u16(x: f64) -> u16 {
    x as u16
}
fn u16_f64(x: u16) -> f64 {
    x as f64
}
fn f64_u32(x: f64) -> u32 {
    x as u32
}
fn u32_f64(x: u32) -> f64 {
    x as f64
}
fn f64_u64(x: f64) -> u64 {
    x as u64
}
fn u64_f64(x: u64) -> f64 {
    x as f64
}
fn f64_usize(x: f64) -> usize {
    x as usize
}
fn usize_f64(x: usize) -> f64 {
    x as f64
}
fn f64_i128(x: f64) -> i128 {
    x as i128
}
fn i128_f64(x: i128) -> f64 {
    x as f64
}
fn f64_u128(x: f64) -> u128 {
    x as u128
}
fn u128_f64(x: u128) -> f64 {
    x as f64
}
fn main() {
    let floats: [f32; 26] = [
        0.0,
        -0.0,
        0.5,
        -0.5,
        1.0,
        -1.0,
        1.9375,
        -1.9375,
        2.0,
        0.125,
        31.0,
        32.0,
        0.1,
        127.5,
        -128.9,
        255.99,
        65535.5,
        2147483648.0,
        -2147483904.0,
        4294967296.0,
        9.3e18,
        -9.3e18,
        1.9e19,
        f32::NAN,
        f32::INFINITY,
        f32::NEG_INFINITY,
    ];
    for x in floats {
        let x = bb(x);
        println!("{x:?} {:?} {:?} {:?}", -x, x as f32, x as f64);
        print!("{} ", f32_i8(x));
        print!("{} ", f32_i16(x));
        print!("{} ", f32_i32(x));
        print!("{} ", f32_i64(x));
        print!("{} ", f32_isize(x));
        print!("{} ", f32_u8(x));
        print!("{} ", f32_u16(x));
        print!("{} ", f32_u32(x));
        print!("{} ", f32_u64(x));
        print!("{} ", f32_usize(x));
        print!("{} ", f32_i128(x));
        print!("{} ", f32_u128(x));
        println!();
    }
    let floats: [f64; 26] = [
        0.0,
        -0.0,
        0.5,
        -0.5,
        1.0,
        -1.0,
        1.9375,
        -1.9375,
        2.0,
        0.125,
        31.0,
        32.0,
        0.1,
        127.5,
        -128.9,
        255.99,
        65535.5,
        2147483648.0,
        -2147483904.0,
        4294967296.0,
        9.3e18,
        -9.3e18,
        1.9e19,
        f64::NAN,
        f64::INFINITY,
        f64::NEG_INFINITY,
    ];
    for x in floats {
        let x = bb(x);
        println!("{x:?} {:?} {:?} {:?}", -x, x as f32, x as f64);
        print!("{} ", f64_i8(x));
        print!("{} ", f64_i16(x));
        print!("{} ", f64_i32(x));
        print!("{} ", f64_i64(x));
        print!("{} ", f64_isize(x));
        print!("{} ", f64_u8(x));
        print!("{} ", f64_u16(x));
        print!("{} ", f64_u32(x));
        print!("{} ", f64_u64(x));
        print!("{} ", f64_usize(x));
        print!("{} ", f64_i128(x));
        print!("{} ", f64_u128(x));
        println!();
    }
    for x in [
        0,
        1,
        77,
        i8::MIN,
        i8::MAX,
        i8::MAX / 2 + 1,
        i8::MAX / 3 * 2,
        i8::MAX - 1,
    ] {
        let x = bb(x);
        println!("{:?} {:?}", i8_f32(x), i8_f64(x));
    }
    for x in [
        0,
        1,
        77,
        i16::MIN,
        i16::MAX,
        i16::MAX / 2 + 1,
        i16::MAX / 3 * 2,
        i16::MAX - 1,
    ] {
        let x = bb(x);
        println!("{:?} {:?}", i16_f32(x), i16_f64(x));
    }
    for x in [
        0,
        1,
        77,
        i32::MIN,
        i32::MAX,
        i32::MAX / 2 + 1,
        i32::MAX / 3 * 2,
        i32::MAX - 1,
    ] {
        let x = bb(x);
        println!("{:?} {:?}", i32_f32(x), i32_f64(x));
    }
    for x in [
        0,
        1,
        77,
        i64::MIN,
        i64::MAX,
        i64::MAX / 2 + 1,
        i64::MAX / 3 * 2,
        i64::MAX - 1,
    ] {
        let x = bb(x);
        println!("{:?} {:?}", i64_f32(x), i64_f64(x));
    }
    for x in [
        0,
        1,
        77,
        isize::MIN,
        isize::MAX,
        isize::MAX / 2 + 1,
        isize::MAX / 3 * 2,
        isize::MAX - 1,
    ] {
        let x = bb(x);
        println!("{:?} {:?}", isize_f32(x), isize_f64(x));
    }
    for x in [
        0,
        1,
        77,
        u8::MIN,
        u8::MAX,
        u8::MAX / 2 + 1,
        u8::MAX / 3 * 2,
        u8::MAX - 1,
    ] {
        let x = bb(x);
        println!("{:?} {:?}", u8_f32(x), u8_f64(x));
    }
    for x in [
        0,
        1,
        77,
        u16::MIN,
        u16::MAX,
        u16::MAX / 2 + 1,
        u16::MAX / 3 * 2,
        u16::MAX - 1,
    ] {
        let x = bb(x);
        println!("{:?} {:?}", u16_f32(x), u16_f64(x));
    }
    for x in [
        0,
        1,
        77,
        u32::MIN,
        u32::MAX,
        u32::MAX / 2 + 1,
        u32::MAX / 3 * 2,
        u32::MAX - 1,
    ] {
        let x = bb(x);
        println!("{:?} {:?}", u32_f32(x), u32_f64(x));
    }
    for x in [
        0,
        1,
        77,
        u64::MIN,
        u64::MAX,
        u64::MAX / 2 + 1,
        u64::MAX / 3 * 2,
        u64::MAX - 1,
    ] {
        let x = bb(x);
        println!("{:?} {:?}", u64_f32(x), u64_f64(x));
    }
    for x in [
        0,
        1,
        77,
        usize::MIN,
        usize::MAX,
        usize::MAX / 2 + 1,
        usize::MAX / 3 * 2,
        usize::MAX - 1,
    ] {
        let x = bb(x);
        println!("{:?} {:?}", usize_f32(x), usize_f64(x));
    }
    for x in [
        0,
        1,
        77,
        i128::MIN,
        i128::MAX,
        i128::MAX / 2 + 1,
        i128::MAX / 3 * 2,
        i128::MAX - 1,
    ] {
        let x = bb(x);
        println!("{:?} {:?}", i128_f32(x), i128_f64(x));
    }
    for x in [
        0,
        1,
        77,
        u128::MIN,
        u128::MAX,
        u128::MAX / 2 + 1,
        u128::MAX / 3 * 2,
        u128::MAX - 1,
    ] {
        let x = bb(x);
        println!("{:?} {:?}", u128_f32(x), u128_f64(x));
    }
    let items = [1.0, 2.5, 4.0, 8.25, 16.0].map(|x| Item { _a: [1; 24], x });
    for i in 0..5 {
        for j in 0..5 {
            print!("{} ", at(bb(&items), i, j));
        }
    }
    println!();
}
