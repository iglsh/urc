// Values remembered behind pointers, joined loads, and copies of known sizes.
use std::cell::Cell;
use std::hint::black_box;

struct Pair {
    a: u32,
    b: u32,
    rest: [u16; 4],
}

#[inline(never)]
unsafe fn raw_alias(x: *mut u32, y: *mut u32) -> u32 {
    unsafe {
        *x = 1;
        *y = 2;
        *x + *y
    }
}

#[inline(never)]
fn cells(x: &Cell<u32>, y: &Cell<u32>) -> u32 {
    x.set(5);
    y.set(y.get() + 1);
    x.get() * 10 + y.get()
}

#[inline(never)]
fn fields(p: &mut Pair, i: usize) -> u32 {
    p.a = 7;
    p.b = 8;
    p.rest[i] = 9;
    p.rest[1] += 1;
    p.a = p.b + p.a;
    p.a * 1000 + p.b * 100 + p.rest[i] as u32
}

#[inline(never)]
unsafe fn field_and_whole(p: *mut Pair, whole: *mut [u8; 16]) -> (u32, u32) {
    unsafe {
        (*p).a = 0x01010101;
        (*p).b = 3;
        (*whole)[0] = 0xff;
        (*whole)[4] = 0xee;
        ((*p).a, (*p).b)
    }
}

#[inline(never)]
fn across_call(x: &mut u32, f: &mut dyn FnMut()) -> u32 {
    *x = 4;
    let before = *x;
    f();
    before + *x
}

#[inline(never)]
fn in_loop(v: &mut [u32], n: usize) -> u32 {
    let mut sum = 0;
    for i in 0..n {
        v[0] += i as u32;
        let first = v[0];
        v[i % 3] ^= 5;
        sum = sum * 3 + first + v[0];
    }
    sum
}

#[inline(never)]
fn read32(w: &[u8]) -> (u32, u32, u16, u64) {
    let little = u32::from_le_bytes([w[0], w[1], w[2], w[3]]);
    let big = u32::from_be_bytes([w[0], w[1], w[2], w[3]]);
    let swapped = u16::from_le_bytes([w[5], w[4]]);
    let long = u64::from_le_bytes([w[1], w[2], w[3], w[4], w[5], w[6], w[7], w[8]]);
    (little, big, swapped, long)
}

#[inline(never)]
fn read_after_write(w: &mut [u8; 8]) -> u32 {
    let (a, b) = (w[0], w[1]);
    w[2] = 0x77;
    let (c, d) = (w[2], w[3]);
    w[0] = 0x99;
    u32::from_le_bytes([a, b, c, d])
}

#[inline(never)]
fn copies(from: &[u8; 64], n: usize) -> u32 {
    let mut to = [0u8; 80];
    unsafe {
        let (f, t) = (from.as_ptr(), to.as_mut_ptr());
        std::ptr::copy_nonoverlapping(f, t, 1);
        std::ptr::copy_nonoverlapping(f.add(1), t.add(3), 3);
        std::ptr::copy_nonoverlapping(f.add(5), t.add(9), 7);
        std::ptr::copy_nonoverlapping(f.add(3), t.add(17), 15);
        std::ptr::copy_nonoverlapping(f.add(9), t.add(33), 33);
        std::ptr::copy_nonoverlapping(f.add(n), t.add(70), n);
        std::ptr::copy(t.add(33), t.add(35), 20);
    }
    to.iter()
        .fold(1u32, |h, &b| h.wrapping_mul(31).wrapping_add(b as u32))
}

#[inline(never)]
fn ranges(x: u64, y: i32) -> (u8, bool, bool, bool, i32) {
    let table = [10u8, 20, 30, 40];
    (
        table[(x & 3) as usize] + table[(x % 4) as usize],
        x % 10 < 10,
        (x as u8 as u64) < 255,
        y % 4 >= 0,
        if y % 4 < -3 { 1 } else { 2 },
    )
}

#[inline(never)]
fn never(x: u32) -> u32 {
    if x > 3 {
        fail(x)
    }
    x + 1
}

#[inline(never)]
fn fail(x: u32) -> ! {
    println!("fail {x}");
    std::process::exit(0)
}

#[inline(never)]
fn passed_on(a: &mut u32, b: &mut u32, c: &mut u32, x: u32, y: u32) -> u32 {
    *a = x + y;
    let taken = *a;
    *b = taken;
    *c = *b;
    *a + *c
}

fn main() {
    let mut one = 0;
    let p = &raw mut one;
    println!("{} {}", unsafe { raw_alias(p, p) }, unsafe {
        raw_alias(p, &mut 0)
    });
    let (c, d) = (Cell::new(1), Cell::new(2));
    println!("{} {}", cells(&c, &d), cells(&c, &c));
    let mut pair = Pair {
        a: 0,
        b: 0,
        rest: [0; 4],
    };
    println!(
        "{} {}",
        fields(&mut pair, black_box(1)),
        fields(&mut pair, black_box(2))
    );
    let whole = &raw mut pair;
    let (a, b) = unsafe { field_and_whole(whole, whole.cast()) };
    println!("{a:x} {b:x}");
    let mut value = 0;
    let q = &raw mut value;
    println!(
        "{}",
        across_call(unsafe { &mut *q }, &mut || println!("called"))
    );
    println!("{}", in_loop(&mut [1, 2, 3], black_box(9)));
    println!("{:x?}", read32(&[1, 2, 3, 4, 5, 6, 7, 8, 9]));
    println!("{:x}", read_after_write(&mut [1, 2, 3, 4, 5, 6, 7, 8]));
    let from: [u8; 64] = std::array::from_fn(|i| i as u8 * 3 + 1);
    println!(
        "{} {}",
        copies(&from, black_box(0)),
        copies(&from, black_box(10))
    );
    for (x, y) in [
        (0, 0),
        (7, -7),
        (255, 5),
        (u64::MAX, i32::MIN + 1),
        (1027, -3),
    ] {
        println!("{:?}", ranges(black_box(x), black_box(y)));
    }
    let (mut a, mut b, mut c) = (0, 0, 0);
    let sum = passed_on(&mut a, &mut b, &mut c, black_box(3), black_box(4));
    println!("{sum} {a} {b} {c}");
    println!("{} {}", never(black_box(2)), never(black_box(4)));
}
