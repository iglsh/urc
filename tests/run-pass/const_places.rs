// What constant evaluation makes of enum casts, lost assignments, parts of arrays and
// distances, and borrows of a part of a constant.
use std::hint::black_box;

#[derive(Clone, Copy)]
enum One {
    A = 42,
}
#[derive(Clone, Copy)]
enum Two {
    A = -5,
    B = 300,
}
#[repr(u8)]
#[derive(Clone, Copy)]
enum Byte {
    A = 200,
    B = 3,
}
const fn one(x: One) -> i64 {
    x as i64
}
const fn two(x: Two) -> i64 {
    x as i64
}
const fn byte(x: Byte) -> i64 {
    x as i64
}
const CASTS: [i64; 5] = [one(One::A), two(Two::A), two(Two::B), byte(Byte::A), byte(Byte::B)];
const SIGNS: (i32, i8) = ((-42i32).signum(), 42i8.signum());

const ASSIGNED: (i32, i32) = {
    let mut x = 0;
    let mut y = 0;
    let _ = true && {
        x = 1;
        false
    };
    let _ = {
        y = 2;
        false
    };
    (x, y)
};

const fn middle<T>(slice: &[T]) -> usize {
    match slice {
        [_, middle @ .., _, _] => middle.len(),
        _ => 99,
    }
}
const PARTS: (usize, usize, [u8; 2], u8) = {
    let array = [1u8, 2, 3, 4, 5];
    let [_, part @ .., _, _] = array;
    let [_, _, ref last @ ..] = array;
    (middle(&array), middle(&[(), (), (), ()]), part, last[2])
};
const DISTANCE: (isize, isize) = unsafe {
    let array = [0u32; 8];
    let start = array.as_ptr();
    let nowhere = 8 as *const u32;
    (start.add(6).offset_from(start.add(1)), nowhere.offset_from(nowhere))
};

const TABLE: [u32; 3] = [10, 20, 30];
const NESTED: ([u8; 2], u16) = ([7, 8], 9);
#[inline(never)]
fn entry(i: usize) -> &'static u32 {
    &TABLE[i]
}
#[inline(never)]
fn nested(i: usize) -> &'static u8 {
    &NESTED.0[i]
}
#[inline(never)]
fn clobber() -> [u64; 64] {
    black_box([u64::MAX; 64])
}

fn main() {
    println!("{CASTS:?} {SIGNS:?} {ASSIGNED:?} {PARTS:?} {DISTANCE:?}");
    println!("{} {}", black_box(One::A) as usize, black_box(Two::A) as i8);
    let (a, b, c) = (entry(black_box(0)), entry(black_box(2)), nested(black_box(1)));
    clobber();
    println!("{a} {b} {c}");
}
