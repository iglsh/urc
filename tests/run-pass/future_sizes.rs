// edition: 2024
// What's not needed after an `.await` isn't part of the future.
use std::future::{Ready, poll_fn, ready};
use std::pin::Pin;
use std::task::Poll;

#[repr(C)]
enum Maybe<F> {
    Future(F),
    Gone,
}

fn main() {
    let empty = async {};
    let buffer = async {
        let sum: u32 = {
            let mut bytes = [0u8; 4096];
            bytes[0] = std::hint::black_box(1);
            bytes.iter().map(|&byte| byte as u32).sum()
        };
        ready(()).await;
        sum
    };
    let joined = async {
        let first: Ready<i32> = ready(0);
        let mut futures = (Maybe::Future(first),);
        let futures = &mut futures;
        poll_fn(move |_| Poll::Ready(matches!(futures.0, Maybe::Gone))).await
    };
    let text = async {
        let value = 5u64;
        poll_fn(|_| Poll::Ready(value.to_string())).await
    };
    // The closure points past `futures`, which is then done with.
    let reborrowed = async {
        let mut disabled = 0u8;
        let mut futures = (ready(0i32),);
        let futures = &mut futures;
        poll_fn(|cx| {
            disabled |= 1;
            let (future, ..) = &mut *futures;
            Pin::new(future).poll(cx)
        })
        .await
    };
    println!("{}", size_of_val(&reborrowed));
    println!("{} {} {}", size_of_val(&empty), size_of_val(&joined), size_of_val(&text));
    println!("{}", size_of_val(&buffer) < 64);
}
