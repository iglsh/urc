// edition: 2021
// Each implementation of a trait's `async fn` has its own future.
use std::future::{ready, Future, Ready};
use std::pin::pin;
use std::task::{Context, Poll, Waker};

fn run<F: Future>(future: F) -> F::Output {
    let mut future = pin!(future);
    let context = &mut Context::from_waker(Waker::noop());
    loop {
        if let Poll::Ready(value) = future.as_mut().poll(context) {
            return value;
        }
    }
}

trait Shape {
    const SIDES: u32;
    async fn name(&self) -> String {
        format!("shape with {} sides", Self::SIDES)
    }
    async fn area(&self, scale: u32) -> u32;
    async fn describe(&self) -> String {
        format!("{}: {}", self.name().await, self.area(2).await)
    }
    async fn twice<T: Clone + Send>(&self, value: T) -> (T, T) {
        (value.clone(), value)
    }
    async fn count(n: u32) -> u32
    where
        Self: Sized,
    {
        if n == 0 { 0 } else { Box::pin(Self::count(n - 1)).await + Self::SIDES }
    }
}

struct Square(u32);
struct Triangle;
struct Wrapper<S>(S);

impl Shape for Square {
    const SIDES: u32 = 4;
    async fn name(&self) -> String {
        "square".to_string()
    }
    async fn area(&self, scale: u32) -> u32 {
        self.0 * self.0 * scale
    }
}

impl Shape for Triangle {
    const SIDES: u32 = 3;
    #[allow(refining_impl_trait)]
    fn area(&self, scale: u32) -> Ready<u32> {
        ready(scale)
    }
    async fn twice<T: Clone + Send>(&self, value: T) -> (T, T) {
        (value.clone(), value.clone())
    }
}

impl<S: Shape> Shape for Wrapper<S> {
    const SIDES: u32 = S::SIDES;
    async fn name(&self) -> String {
        format!("wrapped {}", self.0.name().await)
    }
    async fn area(&self, scale: u32) -> u32 {
        self.0.area(scale + 1).await
    }
}

async fn show<S: Shape>(shape: S) {
    println!("{} {:?}", shape.describe().await, shape.twice(S::SIDES).await);
    println!("{}", S::count(3).await);
}

fn main() {
    run(show(Square(3)));
    run(show(Triangle));
    run(show(Wrapper(Square(5))));
    run(show(Wrapper(Triangle)));
    println!("{}", run(Triangle.area(7)));
}
