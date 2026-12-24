use std::future::Future;
use std::pin::pin;
use std::task::{Context, Poll, Waker};
struct D(&'static str);
impl Drop for D {
    fn drop(&mut self) {
        println!("drop {}", self.0)
    }
}
fn block<F: Future>(f: F) -> F::Output {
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
    fn poll(mut self: std::pin::Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<()> {
        if self.0 {
            Poll::Ready(())
        } else {
            self.0 = true;
            cx.waker().wake_by_ref();
            Poll::Pending
        }
    }
}
fn once<F: FnOnce(u32) -> R, R: Future>(f: F) -> impl Future<Output = R::Output> {
    f(5)
}
fn many<F: Fn(u32) -> R, R: Future<Output = u32>>(f: F) -> u32 {
    block(f(1)) + block(f(2))
}
fn lend_once() -> impl Future<Output = String> {
    let s = String::from("captured");
    let d = D("lend_once");
    let mut n = 1;
    once(async move |x| {
        n += x;
        Yield(false).await;
        let _ = &d;
        format!("{s} {n}")
    })
}
fn unused() {
    let s = String::from("q");
    let d = D("never polled");
    drop(once(async move |x: u32| {
        let _ = &d;
        Yield(false).await;
        s.len() as u32 + x
    }));
    println!("after");
}
fn moves() -> impl Future<Output = (String, usize)> {
    let s = String::from("moved");
    let v = vec![1, 2, 3];
    once(async move |_| {
        let l = v.len();
        Yield(false).await;
        (s, l)
    })
}
fn refs(s: &String) -> u32 {
    many(async move |x| {
        Yield(false).await;
        x + s.len() as u32
    })
}
fn repeated() {
    let v = vec![1u32, 2];
    let d = D("env");
    let mut calls = 0;
    let mut f = async move |x: u32| {
        calls += 1;
        let _ = &d;
        Yield(false).await;
        v.iter().sum::<u32>() + x + calls
    };
    println!("{}", block(f(1)));
    println!("{}", block(f(1)));
}
fn nested() -> usize {
    let s = String::from("nested");
    let f = || {
        let g = move || s.len();
        g() + g()
    };
    f()
}
fn main() {
    println!("{}", block(lend_once()));
    unused();
    println!("{:?}", block(moves()));
    println!("{}", refs(&"four".to_string()));
    repeated();
    println!("{}", nested());
    let k = 3u32;
    println!(
        "{}",
        many(async |x| {
            Yield(false).await;
            x * k
        })
    );
    let g: Box<dyn Fn(u32) -> std::pin::Pin<Box<dyn Future<Output = u32>>>> =
        Box::new(move |x| Box::pin(async move { x + k }));
    println!("{}", block(g(4)));
}
