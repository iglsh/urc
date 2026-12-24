//! `impl Trait` inside the return type of a trait's method.

use std::fmt::Debug;

struct Bound<I, T>(I, T);

impl<I, T: IntoIterator> Bound<I, T> {
    fn all(self) -> impl Iterator<Item = (T::Item,)> {
        self.1.into_iter().map(|x| (x,))
    }
}

trait Source: Sized {
    fn list(self) -> Bound<Self, impl IntoIterator<Item = u32>>;
    fn nested(self) -> Option<impl Iterator<Item = impl Debug + Copy>>;
    fn pair() -> (impl Debug, Vec<impl Into<u64>>);
}

#[derive(Clone, Copy)]
struct Numbers(u32);

impl Source for Numbers {
    fn list(self) -> Bound<Self, impl IntoIterator<Item = u32>> {
        Bound(self, vec![self.0, 2, 3])
    }
    fn nested(self) -> Option<impl Iterator<Item = impl Debug + Copy>> {
        Some((0..self.0).map(|x| (x, 'a')))
    }
    fn pair() -> (impl Debug, Vec<impl Into<u64>>) {
        ("left", vec![1u8, 2])
    }
}

fn show<S: Source + Copy>(source: S) {
    for (x,) in source.list().all() {
        println!("{x}");
    }
    for x in source.nested().unwrap() {
        println!("{x:?}");
    }
    let (left, right) = S::pair();
    let total: u64 = right.into_iter().map(Into::into).sum();
    println!("{left:?} {total}");
}

fn main() {
    show(Numbers(3));
}
