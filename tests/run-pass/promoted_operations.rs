//! What a borrow makes a constant of: the values have to outlive the functions they're
//! written in, and what can fail still has to fail when it's reached.
use std::mem::offset_of;
use std::ops::Deref;

fn parameter<const N: usize>() -> &'static usize {
    &(3 + N)
}

fn shifts() -> &'static [u32] {
    &[1 << 4, 0x100 >> 3, !(1 << 2)]
}

const STEP: i32 = 7;
const fn seven() -> i32 {
    7
}
const COMPUTED: i32 = seven();

fn divisions() -> [&'static i32; 6] {
    [
        &(100 / 7),
        &(100 % STEP),
        &(700 / COMPUTED),
        &(5 / -1),
        &(-6 / 3),
        &(STEP / -1),
    ]
}

struct Fields {
    _small: u8,
    _wide: u32,
}

fn offsets() -> &'static [usize] {
    &[offset_of!(Fields, _small), offset_of!(Fields, _wide), SIZE]
}

const SIZE: usize = size();
const fn size() -> usize {
    8
}

fn block() -> &'static usize {
    &const { size() * 2 }
}

struct Table {
    name: &'static str,
    call: fn(*const ()) -> usize,
}

trait Length {
    const NAME: &'static str;
    fn length(&self) -> usize;
}

impl Length for u16 {
    const NAME: &'static str = "u16";
    fn length(&self) -> usize {
        *self as usize
    }
}

impl Length for String {
    const NAME: &'static str = "String";
    fn length(&self) -> usize {
        self.len()
    }
}

fn table<T: Length>() -> &'static Table {
    &Table {
        name: T::NAME,
        call: |value| unsafe { &*value.cast::<T>() }.length(),
    }
}

fn function() -> impl Deref<Target = fn(fn(&str) -> usize) -> usize> {
    &((|f: fn(&str) -> usize| f("four")) as fn(_) -> _)
}

fn closure() -> &'static dyn Fn(i32) -> i32 {
    &|x| x * STEP
}

struct Generic<T>(T);

impl<T> Generic<T> {
    const NONE: Generic<[Option<T>; 2]> = Generic([None, None]);
}

fn nothing<T>() -> &'static Option<T> {
    &Generic::<T>::NONE.0[1]
}

const INDEX: usize = 2;

fn element() -> &'static u64 {
    &[10, 20, 30][INDEX]
}

const NUMBERS: [u64; 3] = [40, 50, 60];

fn chosen(index: usize) -> &'static u64 {
    &NUMBERS[index]
}

fn quotient(by: i32) -> i32 {
    *&(100 / by)
}

#[derive(Debug, PartialEq)]
struct N(u8);

fn bound() -> &'static N {
    let [_, .., ref last] = [N(1), N(2), N(3)];
    last
}

fn rest() -> &'static [N; 2] {
    let [_, ref rest @ ..] = [N(4), N(5), N(6)];
    rest
}

fn matched() -> &'static (u8, u8) {
    match (1, (2, 3)) {
        (1, ref inner) => inner,
        _ => unreachable!(),
    }
}

/// Uses the stack the functions above had.
#[inline(never)]
fn overwrite(depth: u32) -> u64 {
    let values = std::hint::black_box([depth as u64 + 0x5555; 64]);
    if depth == 0 { values[3] } else { overwrite(depth - 1) + values[7] }
}

fn divide<const N: i32>() -> i32 {
    *&(10 / N)
}

fn shift<const N: u32>() -> i32 {
    *&(1 << N)
}

fn main() {
    let kept = (
        (parameter::<13>(), parameter::<39>(), shifts(), divisions()),
        (offsets(), block(), table::<u16>(), table::<String>()),
        (function(), closure(), nothing::<String>(), element()),
        (bound(), rest(), matched(), chosen(1)),
    );
    std::hint::black_box(overwrite(20));
    let (parameters, tables, functions, patterns) = kept;
    println!("{parameters:?}");
    println!("{:?} {}", tables.0, tables.1);
    let (number, text) = (9u16, String::from("hello"));
    println!("{} {}", tables.2.name, (tables.2.call)((&raw const number).cast()));
    println!("{} {}", tables.3.name, (tables.3.call)((&raw const text).cast()));
    println!("{} {}", functions.0(str::len), functions.1(6));
    println!("{:?} {}", functions.2, functions.3);
    println!("{patterns:?}");
    println!("{} {}", divide::<3>(), shift::<5>());
    std::panic::set_hook(Box::new(|_| {}));
    println!("{}", std::panic::catch_unwind(divide::<0>).is_err());
    println!("{}", quotient(9));
    println!("{}", std::panic::catch_unwind(|| quotient(0)).is_err());
}
