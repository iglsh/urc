// Calling `f` of type `&F` uses `*f`: a closure captures that, not the reference.
use std::collections::BTreeMap;

type Table = &'static [(&'static str, fn(&mut u32, u32))];
const TABLE: Table = &[("add", |s, x| *s += x), ("mul", |s, x| *s *= x)];

fn boxed() -> BTreeMap<&'static str, Box<dyn Fn(u32) -> u32>> {
    let mut map: BTreeMap<_, Box<dyn Fn(u32) -> u32>> = BTreeMap::new();
    for (name, f) in TABLE {
        map.insert(
            *name,
            Box::new(|x| {
                let mut state = 3;
                f(&mut state, x);
                state
            }),
        );
    }
    map
}

fn generic<'a, F: Fn(u8) -> u8 + ?Sized>(f: &'a F) -> impl Fn(u8) -> u8 + use<'a, F> {
    |x| f(f(x))
}

fn counter<'a>(f: &'a mut dyn FnMut() -> u32) -> impl FnMut() -> u32 + use<'a> {
    || f() + f()
}

fn clobber(n: u64) -> u64 {
    let v = [n; 64];
    std::hint::black_box(&v).iter().sum()
}

fn main() {
    let map = boxed();
    clobber(7);
    for (name, f) in &map {
        println!("{name} {}", f(5));
    }
    let add = |x| x + 1;
    let twice = generic(&add);
    let object: &dyn Fn(u8) -> u8 = &twice;
    let four = generic(object);
    clobber(9);
    println!("{} {}", twice(1), four(1));
    let mut n = 0;
    let mut next = || {
        n += 1;
        n
    };
    let mut pair = counter(&mut next);
    println!("{} {}", pair(), pair());
    let nested = &&&add;
    println!("{}", nested(4));
    unsafe fn risky(x: u8) -> u8 {
        x
    }
    let risky = &(risky as unsafe fn(u8) -> u8);
    println!("{}", unsafe { risky(8) });
}
