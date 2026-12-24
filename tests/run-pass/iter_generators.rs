#![feature(iter_macro, coroutines, yield_expr)]
use std::cell::Cell;
struct Noisy<'a>(&'a Cell<u32>, u32);
impl Drop for Noisy<'_> {
    fn drop(&mut self) {
        self.0.set(self.0.get() * 10 + self.1);
    }
}
fn collatz(mut n: u32) -> impl Iterator<Item = u32> {
    std::iter::iter!(move || {
        while n != 1 {
            yield n;
            n = if n % 2 == 0 { n / 2 } else { 3 * n + 1 };
        }
        yield 1;
    })()
}
fn main() {
    let make = std::iter::iter!(|limit: u32| {
        for v in 1..=3 {
            if v > limit {
                return;
            }
            yield v;
        }
    });
    assert_eq!(make(9).collect::<Vec<_>>(), [1, 2, 3]);
    assert_eq!(make(2).collect::<Vec<_>>(), [1, 2]);
    println!("{:?}", collatz(6).collect::<Vec<_>>());
    let log = Cell::new(0);
    {
        let mut it = std::iter::iter!(|| {
            let _a = Noisy(&log, 1);
            yield 1;
            let _b = Noisy(&log, 2);
            yield 2;
            let _c = Noisy(&log, 3);
            yield 3;
        })();
        assert_eq!((it.next(), it.next()), (Some(1), Some(2)));
        assert_eq!(log.get(), 0);
    }
    println!("{}", log.get());
    log.set(0);
    let mut it = std::iter::iter!(|| {
        let _a = Noisy(&log, 1);
        yield String::from("x");
    })();
    assert_eq!(it.next().as_deref(), Some("x"));
    assert_eq!(it.next(), None);
    assert_eq!(log.get(), 1);
    assert_eq!(it.next(), None);
    let boxed: Box<dyn Iterator<Item = u32> + '_> = Box::new(make(3).map(|x| x * 2));
    println!("{}", boxed.sum::<u32>());
}
