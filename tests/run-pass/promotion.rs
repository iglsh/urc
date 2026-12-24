use std::borrow::Cow;
use std::cell::Cell;
use std::fmt::Debug;

// Shared borrows of constant expressions live forever, wherever they are written.
type Names = Cow<'static, [Cow<'static, str>]>;
#[derive(Debug, Clone, Copy, PartialEq)]
enum Shape {
    Unit,
    Tuple(u8, &'static str),
    Named {
        x: i32,
        next: Option<&'static Shape>,
    },
}
#[derive(Debug)]
struct Holder {
    names: Names,
    shape: &'static Shape,
    boxed: &'static Option<Box<u8>>,
}
const LIMIT: usize = 7;
const EMPTY: Option<String> = None;
const TABLE: (u8, [&str; 2]) = (4, ["p", "q"]);

macro_rules! names { ($($x:expr),*) => {{ { Cow::Borrowed(&[$(Cow::Borrowed($x)),*]) } }}; }

fn holder() -> Holder {
    Holder {
        names: names!["unix", "bsd"],
        shape: &Shape::Named {
            x: -3,
            next: Some(&Shape::Tuple(1, "in")),
        },
        boxed: &None,
    }
}
fn numbers() -> [&'static i64; 4] {
    [&(1 + 2 * 3), &-5, &!0, &(LIMIT as i64 - 1)]
}
fn slices<'a>() -> &'a [&'a dyn Debug] {
    &[&1u8, &"two", &Some(3.5f32), &[4, 5], &Shape::Unit]
}
fn constants() -> (
    &'static Option<String>,
    &'static Option<Cell<u8>>,
    &'static u8,
    &'static &'static str,
) {
    (&EMPTY, &None, &TABLE.0, &TABLE.1[1])
}
fn generic<T: 'static>() -> &'static Option<T> {
    &None
}
fn next(x: u8) -> char {
    (x + 1) as char
}
fn functions() -> &'static [fn(u8) -> char] {
    &[char::from, next]
}
fn matched(x: u8) -> &'static [&'static str] {
    match x {
        0 => &[],
        1 => &["one"],
        _ => {
            let many = &["many", "more"];
            many
        }
    }
}
struct Loud(u8);
impl Drop for Loud {
    fn drop(&mut self) {
        println!("drop {}", self.0);
    }
}
fn clobber() {
    std::hint::black_box([0xAAu8; 4096]);
}

fn main() {
    let (h, n, s, c, f) = (holder(), numbers(), slices(), constants(), functions());
    let g = (generic::<Vec<u8>>(), matched(0), matched(1), matched(2));
    clobber();
    println!("{h:?} {n:?} {s:?}");
    println!("{:?} {} {} {}", c.0, c.1.is_none(), c.2, c.3);
    println!("{:?} {} {}", g, f[0](65), f[1](65));
    let implicit = [
        Shape::Tuple(3, "x"),
        Shape::Named {
            x: 1 - 2,
            next: None,
        },
    ]
    .iter();
    clobber();
    println!("{:?}", implicit);
    // Not constants: a destructor runs, a cell is new each time.
    println!("{}", (&Loud(1)).0);
    for _ in 0..2 {
        let cell = &Cell::new(1);
        cell.set(cell.get() + 1);
        println!("{}", cell.get());
    }
}
