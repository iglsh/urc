// Operands keep the value they had when it was their turn, whatever later ones write, and
// belong to the expression until it takes them: also when a later one panics or leaves.
#![feature(never_type)]
#![allow(static_mut_refs, unreachable_code, unused_variables, unused_assignments)]
use std::cell::RefCell;
use std::ops::{Deref, DerefMut};
use std::panic::{AssertUnwindSafe, catch_unwind};

thread_local!(static LOG: RefCell<Vec<u32>> = const { RefCell::new(Vec::new()) });

struct Noisy(u32);

impl Drop for Noisy {
    fn drop(&mut self) {
        LOG.with(|log| log.borrow_mut().push(self.0));
    }
}

fn log(what: &str) {
    println!("{what}: {:?}", LOG.take());
}

fn three(a: i32, b: i32, c: i32) -> i32 {
    a * 100 + b * 10 + c
}

#[derive(Clone, Copy, Debug)]
struct Point {
    x: i32,
    y: i32,
    z: i32,
}

impl Point {
    fn plus(self, other: i32) -> i32 {
        self.x + other
    }
}

fn values() {
    let mut x = 1;
    println!("{}", x + { x = 5; x } + x);
    println!("{}", three(x, { x += 1; x }, { x += 1; x }));
    println!("{:?}", (x, { x = 0; x }, [x, { x = 3; x }, x]));
    let p = Point { z: x, y: { x = 8; x }, x };
    println!("{p:?}");
    let mut p = p;
    println!("{}", p.plus({ p.x = 100; 1 }));
    println!("{:?}", Point { x: p.x, ..{ p.x = 0; p } });
    let mut f: fn(i32) -> i32 = |a| a + 1;
    println!("{}", f({ f = |a| a * 100; 7 }));
    println!("{}", f(7));
    let r = &mut x;
    println!("{}", *r + { *r = 2; 1 });
    let mut array = [1, 2, 3];
    let mut i = 0;
    array[{ i += 1; i }] = i;
    array[{ i += 1; i }] += i;
    println!("{array:?}");
    println!("{}", i < { i = 0; 1 });
    let boxed = Box::new(4);
    println!("{}", *boxed + { drop(boxed); 1 });
}

fn panics() {
    let _ = catch_unwind(|| {
        (Noisy(1), &Noisy(2), Noisy(3), &Noisy(4), panic!());
    });
    log("tuple");
    let _ = catch_unwind(|| {
        let first = Noisy(1);
        let second = [Noisy(2), Noisy(3), std::hint::black_box(panic!())];
    });
    log("array");
    let _ = catch_unwind(|| {
        let outer = Noisy(1);
        {
            let inner = Noisy(2);
            std::mem::forget((Noisy(3), std::hint::black_box(&Noisy(4)), panic!() as i32));
        }
    });
    log("call");
}

const FIRST: Noisy = Noisy(0);
const SECOND: Noisy = Noisy(1);
static KEPT: Noisy = Noisy(9);

fn constants() {
    loop {
        std::mem::forget(({ FIRST }, SECOND, Noisy(2), break));
    }
    log("break");
    println!("{} {}", SECOND.0, KEPT.0);
    log("field of a constant");
    let kept = &&(Noisy(7), 5).1;
    println!("{kept}");
    log("part of a temporary");
    let none = [Noisy(3); 0];
    log("no elements");
    let none: [Noisy; 0] = [FIRST; 0];
    log("no constants");
}

fn choices(target: (bool, bool, bool)) -> u32 {
    let mut tried = 0;
    match ((false, true), (false, true), (false, true)) {
        ((a, _) | (_, a), (b, _) | (_, b), (c, _) | (_, c))
            if { tried += 1; (a, b, c) == target } => tried,
        _ => 0,
    }
}

fn patterns() {
    for i in 0..8 {
        print!("{} ", choices((i & 4 != 0, i & 2 != 0, i & 1 != 0)));
    }
    println!();
    for flag in [true, false] {
        match (flag, Noisy(1), Noisy(2)) {
            (true, x, y) | (false, y, x) => {}
        }
        log("match");
        let ((true, x, y) | (false, y, x)) = (flag, Noisy(1), Noisy(2));
        std::mem::drop(());
        if let (true, x, y) | (false, y, x) = (flag, Noisy(3), Noisy(4)) {}
        log("if let");
    }
    log("let");
    // More alternatives than are worth telling apart.
    let bits = [0u8, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1];
    println!("{}", matches!(bits, [0 | 9, 1 | 9, 2 | 9, 3 | 9, 0 | 9, 1 | 9, 2 | 9, 3 | 9,
        0 | 9, 1 | 9, 2 | 9, 3 | 9, 8 | 0, 9 | 1]));
}

struct Mutable<T>(T, u32);

impl<T> Deref for Mutable<T> {
    type Target = T;
    fn deref(&self) -> &T {
        println!("deref");
        &self.0
    }
}

impl<T> DerefMut for Mutable<T> {
    fn deref_mut(&mut self) -> &mut T {
        println!("deref_mut");
        self.1 += 1;
        &mut self.0
    }
}

fn borrows() {
    let mut pair = Mutable((1, 2), 0);
    match *pair {
        (ref mut a, ref b) => *a += *b,
    }
    let (ref a, ref mut b) = *pair;
    *b += *a;
    if let (3, ref a) = *pair {
        println!("{a}");
    }
    println!("{}", pair.1);
}

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    values();
    panics();
    constants();
    patterns();
    borrows();
    let _ = catch_unwind(AssertUnwindSafe(|| {}));
}
