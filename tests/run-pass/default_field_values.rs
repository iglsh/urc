#![feature(default_field_values)]
// Fields left out before `..` take the default values of their declaration.
use std::borrow::Cow;

const fn seven() -> u32 {
    7
}

#[derive(Debug, Default)]
struct Options {
    name: Cow<'static, str> = Cow::Borrowed("none"),
    parent: Option<Cow<'static, str>> = None,
    items: &'static [u8] = &[1, 2, 3],
    level: u32 = seven() * 2,
    explicit: Vec<u8>,
}

#[derive(Debug)]
struct Sized<T, const N: usize> {
    size: usize = std::mem::size_of::<T>() * N,
    list: Vec<T> = Vec::new(),
}

#[derive(Debug, Default)]
enum Shape {
    #[default]
    Square { side: i64 = -4, unit: Option<char> = Some('m') },
    #[allow(dead_code)]
    Round(f32),
}

const CONST: Options = Options {
    level: 1,
    explicit: Vec::new(),
    ..
};
static STATIC: Sized<u16, 5> = Sized { .. };

fn generic<T: std::fmt::Debug>() -> Sized<T, 3> {
    Sized { .. }
}

struct Loud(&'static str);
impl Drop for Loud {
    fn drop(&mut self) {
        println!("drop {}", self.0);
    }
}
struct Holder {
    first: Loud = Loud("default"),
    second: Loud,
}

fn main() {
    println!("{:?}", Options::default());
    println!(
        "{:?}",
        Options {
            name: "x".to_string().into(),
            explicit: vec![9],
            ..
        }
    );
    println!("{CONST:?} {STATIC:?}");
    println!("{:?} {:?}", generic::<u64>(), generic::<String>().size);
    println!("{:?} {:?}", Shape::default(), Shape::Square { side: 2, .. });
    let holder = Holder {
        second: Loud("given"),
        ..
    };
    println!("{} {}", holder.first.0, holder.second.0);
}
