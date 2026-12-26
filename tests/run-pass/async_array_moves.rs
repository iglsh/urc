// edition: 2024
use std::future::Future; use std::pin::{pin, Pin}; use std::task::{Context, Poll, Waker};
struct D(&'static str);
impl Drop for D { fn drop(&mut self) { println!("  drop {}", self.0); } }
struct Yield(bool);
impl Future for Yield { type Output = (); fn poll(mut self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<()> { if self.0 { Poll::Ready(()) } else { self.0 = true; Poll::Pending } } }
async fn one() { let a = [D("a"), D("b"), D("c")]; let [x, ..] = a; Yield(false).await; println!("  got {}", x.0); drop(x); Yield(false).await; println!("  end"); }
async fn rest() { let a = [D("a"), D("b"), D("c"), D("d")]; let [_, mid @ .., last] = a; Yield(false).await; println!("  mid {}", mid.len()); drop(last); Yield(false).await; drop(mid); Yield(false).await; }
async fn param([a, _, c]: [D; 3]) { Yield(false).await; println!("  {} {}", a.0, c.0); }
async fn nested(cond: bool) { let a = [(D("a"), D("b")), (D("c"), D("d"))]; if cond { let [(x, _), _] = a; Yield(false).await; drop(x); println!("  x"); Yield(false).await; } Yield(false).await; println!("  end"); }
fn run(name: &str, polls: usize, f: impl Future<Output = ()>) { println!("{name} {polls}"); let mut cx = Context::from_waker(Waker::noop()); let mut f = Box::pin(f); for _ in 0..polls { if f.as_mut().poll(&mut cx).is_ready() { println!("  ready"); break; } } println!("  leaving"); }
fn main() { let _ = pin!(async {}); for n in 0..5 { run("one", n, one()); run("rest", n, rest()); run("param", n, param([D("a"), D("b"), D("c")])); run("nested", n, nested(true)); run("nested not", n, nested(false)); } }
