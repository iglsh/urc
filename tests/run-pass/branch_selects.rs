// Branches that only choose between values, and those that look like it but aren't.
use std::hint::black_box as bb;

#[derive(Clone, Copy, Debug, PartialEq)]
enum Color {
    Red = 3,
    Blue = -7,
}

fn pick<T>(c: bool, a: T, b: T) -> T {
    if c {
        a
    } else {
        b
    }
}
fn largest(v: &[f64]) -> f64 {
    let mut m = v[0];
    for &x in v {
        if x > m {
            m = x;
        }
    }
    m
}
fn swap_if(c: bool, mut a: u32, mut b: u32) -> (u32, u32) {
    if c {
        let t = a;
        a = b;
        b = t;
    }
    (a, b)
}
fn step(c: bool, mut a: i64, mut b: i64) -> (i64, i64) {
    if c {
        a = b.wrapping_add(1);
        b = a.wrapping_sub(5);
    } else {
        b ^= a;
    }
    (a, b)
}
fn flip(mut c: bool, mut n: i8) -> (bool, i8) {
    if c {
        c = false;
        n = n.wrapping_add(100);
    } else {
        c = true;
    }
    (c, n)
}
fn count(v: &[u8]) -> (usize, usize) {
    let (mut even, mut odd) = (0, 0);
    for &x in v {
        if x % 2 == 0 {
            even += 1;
        } else {
            odd += 1;
        }
    }
    (even, odd)
}
fn clamp(x: i16, lo: i16, hi: i16) -> i16 {
    if x < lo {
        lo
    } else if x > hi {
        hi
    } else {
        x
    }
}
fn read(p: Option<&i32>, other: i32) -> i32 {
    match p {
        Some(x) => *x,
        None => other,
    }
}
fn slice<'a>(c: bool, a: &'a [u8], b: &'a [u8]) -> &'a [u8] {
    if c {
        a
    } else {
        b
    }
}
fn nearest(v: &[u32], x: u32) -> usize {
    let (mut lo, mut hi) = (0, v.len());
    while lo < hi {
        let mid = (lo + hi) / 2;
        if v[mid] < x {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}
fn nan(a: f32, b: f32) -> [f32; 4] {
    [
        if a < b { a } else { b },
        if a <= b { a } else { b },
        if !(a > b) { a } else { b },
        if a != b { a } else { b },
    ]
}

fn main() {
    for c in [true, false] {
        let c = bb(c);
        println!(
            "{} {} {}",
            pick(c, 1u8, 255),
            pick(c, -1i8, 7),
            pick(c, i64::MIN, 9)
        );
        println!(
            "{} {:?} {:?}",
            pick(c, 'a', '\u{10ffff}'),
            pick(c, Color::Red, Color::Blue),
            pick(c, "x", "yy")
        );
        println!(
            "{} {} {}",
            pick(c, 1.5f32, -0.0),
            pick(c, 2.5f64, f64::NAN),
            pick(c, 1u128 << 90, 3)
        );
        println!(
            "{:?} {:?} {:?}",
            swap_if(c, 1, 2),
            step(c, 10, 20),
            flip(c, 100)
        );
        println!(
            "{:?} {}",
            slice(c, b"abc", b"de"),
            pick(c, Color::Red, Color::Blue) as i32
        );
    }
    println!(
        "{} {}",
        largest(&[1.0, 9.5, -3.0]),
        largest(&[f64::NAN, 1.0])
    );
    println!("{:?}", count(bb(&[1, 2, 3, 4, 6, 9, 255])));
    println!("{:?}", [-300, -5, 0, 5, 300].map(|x| clamp(bb(x), -5, 5)));
    println!("{} {}", read(bb(Some(&4)), 5), read(bb(None), 5));
    println!(
        "{:?}",
        [0, 1, 5, 6, 100].map(|x| nearest(bb(&[1, 3, 5, 7]), x))
    );
    println!(
        "{:?} {:?}",
        nan(bb(1.0), bb(2.0)),
        nan(bb(f32::NAN), bb(2.0))
    );
}
