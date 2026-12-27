// Backtraces name the functions, and types and traits in the way of `rustc`.
use std::backtrace::{Backtrace, BacktraceStatus};
use std::hint::black_box;

trait Speak {
    fn speak(&self) -> Backtrace;
}

struct Cat<T>(T);

impl<T> Cat<T> {
    #[inline(never)]
    fn purr(&self) -> Backtrace {
        black_box(Backtrace::force_capture())
    }
}

impl<T> Speak for Cat<T> {
    #[inline(never)]
    fn speak(&self) -> Backtrace {
        black_box(self.purr())
    }
}

impl Speak for [u8; 2] {
    #[inline(never)]
    fn speak(&self) -> Backtrace {
        black_box(Cat(self[0]).speak())
    }
}

#[inline(never)]
fn free() -> Backtrace {
    black_box([1u8, 2].speak())
}

fn main() {
    let trace = free();
    println!("{}", trace.status() == BacktraceStatus::Captured);
    let text = trace.to_string();
    let names = text
        .lines()
        .filter_map(|line| line.trim_start().split_once(": "))
        .map(|(_, name)| name)
        .filter(|name| name.contains("backtraces::"));
    for name in names {
        println!("{name}");
    }
}
