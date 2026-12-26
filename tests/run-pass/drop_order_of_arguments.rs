// edition: 2024
use std::future::Future; use std::pin::Pin; use std::task::{Context, Poll, Waker};
struct D(&'static str);
impl Drop for D { fn drop(&mut self) { println!("  drop {}", self.0); } }
struct Yield(bool);
impl Future for Yield { type Output = (); fn poll(mut self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<()> { if self.0 { Poll::Ready(()) } else { self.0 = true; Poll::Pending } } }
async fn tup((a, _, c): (D, D, D)) { Yield(false).await; println!("  {} {}", a.0, c.0); }
async fn tupl(t: (D, D, D)) { let (a, _, c) = t; Yield(false).await; println!("  {} {}", a.0, c.0); }
fn sync((a, _, c): (D, D, D)) { println!("  {} {}", a.0, c.0); }
async fn two(x: D, (a, _): (D, D), _: D, y: D) { Yield(false).await; println!("  {} {} {}", a.0, x.0, y.0); }
fn run(name: &str, polls: usize, f: impl Future<Output = ()>) { println!("{name} {polls}"); let mut cx = Context::from_waker(Waker::noop()); let mut f = Box::pin(f); for _ in 0..polls { if f.as_mut().poll(&mut cx).is_ready() { println!("  ready"); break; } } println!("  leaving"); }
fn stwo(x: D, (a, _): (D, D), _: D, y: D) { println!("  {} {} {}", a.0, x.0, y.0); }
fn cap(n: usize) { let (a, b, c) = (D("a"), D("b"), D("c")); run("cap", n, async move { let l = D("l"); Yield(false).await; println!("  {}", l.0); let _m = &c; drop(b); Yield(false).await; let _k = &a; }); }
async fn scopes(x: D) { let a = D("a"); { let b = D("b"); Yield(false).await; let _c = D("c"); Yield(false).await; let _ = &b; } let d = D("d"); two(D("x2"), (D("a2"), D("b2")), D("_2"), D("y2")).await; let _ = (&a, &d, &x); }
fn main() { stwo(D("x"), (D("a"), D("b")), D("_"), D("y")); for n in 0..5 { cap(n); run("scopes", n, scopes(D("x"))); } sync((D("a"), D("b"), D("c"))); for n in 0..3 { run("tup", n, tup((D("a"), D("b"), D("c")))); run("tupl", n, tupl((D("a"), D("b"), D("c")))); run("two", n, two(D("x"), (D("a"), D("b")), D("_"), D("y"))); } }
