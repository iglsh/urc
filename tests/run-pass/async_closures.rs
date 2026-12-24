use std::future::Future;
use std::pin::pin;
use std::task::{Context, Poll, Waker};
fn block_on<F: Future>(f: F) -> F::Output {
    let mut f = pin!(f);
    let mut cx = Context::from_waker(Waker::noop());
    loop {
        if let Poll::Ready(v) = f.as_mut().poll(&mut cx) {
            return v;
        }
    }
}
struct Yield(bool);
impl Future for Yield {
    type Output = ();
    fn poll(mut self: std::pin::Pin<&mut Self>, _: &mut Context<'_>) -> Poll<()> {
        if self.0 {
            Poll::Ready(())
        } else {
            self.0 = true;
            Poll::Pending
        }
    }
}
fn main() {
    let base = 10;
    let add = async |x: u32, s: String| {
        Yield(false).await;
        x + base + s.len() as u32
    };
    println!("{}", block_on(add(1, "abc".into())));
    println!("{}", block_on(add(2, "".into())));
    let mut n = 0;
    let mut inc = async |by: u32| {
        Yield(false).await;
        n += by;
    };
    block_on(inc(3));
    block_on(inc(4));
    println!("{n}");
    let q = async |x: Result<u32, String>| -> Result<u32, String> { Ok(x? + 1) };
    println!(
        "{:?} {:?}",
        block_on(q(Ok(1))),
        block_on(q(Err("e".into())))
    );
}
