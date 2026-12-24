#![allow(dead_code)]
//! Sizes, field offsets and enum tags are the ones rustc picks.

use std::cell::{Cell, RefCell};
use std::mem::{align_of, offset_of, size_of};
use std::num::NonZeroU8;
use std::rc::Rc;

struct Mixed {
    a: u8,
    b: u64,
    c: u16,
    d: bool,
    e: u32,
}

struct Pair(u8, u32);
struct Bytes(u8, [u8; 4], u32, bool);
struct NicheLast(u64, u8, bool, u16);
struct Tail<T: ?Sized> {
    a: u8,
    b: u32,
    tail: T,
}

#[repr(C)]
struct Declared {
    a: u8,
    b: u64,
    c: u8,
}

#[repr(packed)]
struct Packed {
    a: u8,
    b: u64,
    c: u16,
}

#[repr(align(32))]
struct Aligned(u8, u16);

enum Single {
    Only(u8, u32),
}

enum Never {}

enum Tagged {
    A(u8),
    B(u32, u8),
    C(u64),
    D,
}

enum Boxed {
    A(Box<u8>, u32, u8),
    B(Box<u8>),
    C(u32),
    D,
    E(u8, u8),
}

enum MidData {
    A,
    B(char),
    C,
    D,
}

enum Bools {
    A(bool, u32),
    B(u16),
    C,
}

enum Negative {
    A = -1,
    B = 0,
    C = 1,
}

enum Wide {
    A = 0,
    B = 1000,
}

#[repr(u8)]
enum Fixed {
    A(u32),
    B(u8, u64, u8),
}

#[repr(C)]
enum CEnum {
    A(u8),
    B(u64),
}

struct Visibility {
    kind: VisibilityKind,
    span: (u32, u32),
}

enum VisibilityKind {
    Public,
    Restricted { path: Box<u8>, id: u32, shorthand: bool },
    Inherited,
}

struct Item<K> {
    attrs: Box<u8>,
    id: u32,
    span: (u32, u32),
    vis: Visibility,
    kind: K,
    tokens: Option<Rc<u8>>,
}

macro_rules! show {
    ($($t:ty),* $(,)?) => {
        $(println!("{}: {} {} {}", stringify!($t), size_of::<$t>(), align_of::<$t>(), size_of::<Option<$t>>());)*
    };
}

fn bytes<T>(value: &T) -> &[u8] {
    unsafe { std::slice::from_raw_parts(value as *const T as *const u8, size_of::<T>()) }
}

fn sum(tail: &Tail<[u16]>) -> u32 {
    tail.a as u32 + tail.b + tail.tail.iter().map(|&v| v as u32).sum::<u32>()
}

fn describe(value: &Boxed) -> String {
    match value {
        Boxed::A(a, b, c) => format!("A {a} {b} {c}"),
        Boxed::B(a) => format!("B {a}"),
        Boxed::C(a) => format!("C {a}"),
        Boxed::D => "D".into(),
        Boxed::E(a, b) => format!("E {a} {b}"),
    }
}

fn never(value: Result<u32, Never>) -> u32 {
    let Ok(value) = value;
    value
}

fn main() {
    show!(
        Mixed, Pair, Bytes, NicheLast, Tail<u8>, Tail<u64>, Declared, Packed, Aligned, Single,
        Never, Tagged, Boxed, MidData, Bools, Negative, Wide, Fixed, CEnum, Visibility,
        VisibilityKind, Item<Tagged>, Item<Boxed>, (u8, u32, u8), (u8, u32, u8, u8), (u8, u64),
        Result<u32, Never>, Result<(), Box<u8>>, Option<Option<bool>>, Option<Option<Option<char>>>,
        Result<String, u32>, Result<Vec<u8>, String>, Option<(bool, u32)>, Option<NonZeroU8>,
        Cell<bool>, RefCell<bool>, Option<Cell<Box<u8>>>, Option<(u32, Cell<u8>)>,
        std::cmp::Ordering, Option<std::cmp::Ordering>, Result<std::cmp::Ordering, u8>,
        Option<std::ops::Range<u8>>, Option<&str>, Option<Option<&str>>, Result<u8, u16>,
        std::borrow::Cow<'static, str>, Option<std::borrow::Cow<'static, [u8]>>,
        Result<[u8; 3], [u16; 5]>, Option<i128>, (u8, i128, u16),
    );
    println!(
        "{} {} {} {} {}",
        offset_of!(Mixed, a),
        offset_of!(Mixed, b),
        offset_of!(Mixed, c),
        offset_of!(Mixed, d),
        offset_of!(Mixed, e)
    );
    println!("{} {} {} {}", offset_of!(Bytes, 0), offset_of!(Bytes, 1), offset_of!(Bytes, 2), offset_of!(Bytes, 3));
    println!("{} {} {} {}", offset_of!(NicheLast, 0), offset_of!(NicheLast, 1), offset_of!(NicheLast, 2), offset_of!(NicheLast, 3));
    println!("{} {} {}", offset_of!(Packed, a), offset_of!(Packed, b), offset_of!(Packed, c));
    println!("{} {} {}", offset_of!(Tail<u64>, a), offset_of!(Tail<u64>, b), offset_of!(Tail<u64>, tail));

    println!("{:?}", bytes(&[None, Some(true), Some(false)]));
    println!("{:?}", bytes(&[None, Some(None), Some(Some(true))]));
    println!("{:?}", bytes(&[None, Some('a')]));
    println!("{:?}", bytes(&[MidData::A, MidData::B('b'), MidData::C, MidData::D]));
    println!("{:?}", bytes(&[Negative::A, Negative::B, Negative::C]));
    println!("{:?}", bytes(&[Wide::A, Wide::B]));
    println!("{:?}", bytes(&[None, Some(std::cmp::Ordering::Less)]));

    let tail: &Tail<[u16]> = &Tail { a: 1, b: 2, tail: [3u16, 4, 5] };
    println!("{} {}", sum(tail), std::mem::size_of_val(tail));
    let object: &Tail<dyn std::fmt::Debug> = &Tail { a: 1, b: 2, tail: 7u64 };
    println!("{} {} {:?}", object.a, object.b, &object.tail);
    for value in [
        Boxed::A(Box::new(1), 2, 3),
        Boxed::B(Box::new(4)),
        Boxed::C(5),
        Boxed::D,
        Boxed::E(6, 7),
    ] {
        println!("{}", describe(&value));
    }
    println!("{}", never(Ok(9)));
    static ITEMS: [Bools; 3] = [Bools::A(true, 1), Bools::B(2), Bools::C];
    for item in &ITEMS {
        println!("{}", match item {
            Bools::A(a, b) => *a as u32 + b,
            Bools::B(a) => *a as u32,
            Bools::C => 100,
        });
    }
}
