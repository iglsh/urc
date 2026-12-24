use std::future::Future;
use std::pin::pin;
use std::task::{Context, Poll, Waker};
struct D(&'static str);
impl Drop for D { fn drop(&mut self) { println!("drop {}", self.0) } }
fn block<F: Future>(f: F) -> F::Output { let mut f = pin!(f); let mut cx = Context::from_waker(Waker::noop()); loop { if let Poll::Ready(v) = f.as_mut().poll(&mut cx) { return v } } }
struct Yield(bool);
impl Future for Yield { type Output = (); fn poll(mut self: std::pin::Pin<&mut Self>, _: &mut Context<'_>) -> Poll<()> { if self.0 { Poll::Ready(()) } else { self.0 = true; Poll::Pending } } }
async fn by_ref<F: AsyncFn(u32) -> u32>(f: F) -> u32 { f(1).await + f(2).await }
async fn by_mut(mut f: impl AsyncFnMut(&str) -> usize) -> usize { f("a").await + f("bcd").await }
async fn by_once<T>(f: impl AsyncFnOnce() -> T) -> T { f().await }
async fn pass(f: &impl AsyncFn(u32) -> u32) -> u32 { by_ref(f).await + by_ref(&f).await }
async fn plain(x: u32) -> u32 { x * 10 }
async fn retry<E: std::fmt::Debug>(f: impl AsyncFn(usize) -> Result<u8, E>) -> u8 { for i in 0.. { match f(i).await { Ok(v) => return v, Err(e) => println!("retry {e:?}") } } 0 }
fn main() {
    let s = String::from("cap"); let d = D("ref env");
    println!("{}", block(by_ref(async move |x| { let _ = &d; Yield(false).await; x + s.len() as u32 })));
    let mut log = vec![]; println!("{}", block(by_mut(async |s: &str| { log.push(s.to_string()); Yield(false).await; log.len() + s.len() }))); println!("{log:?}");
    let mut n = 0; println!("{}", block(by_mut(async move |s| { n += s.len(); Yield(false).await; n })));
    let d = D("once"); println!("{}", block(by_once(async move || { Yield(false).await; let e = d; e.0.len() })));
    let d = D("once lent"); println!("{}", block(by_once(async move || { Yield(false).await; d.0.len() })));
    let k = 4; println!("{}", block(pass(&async |x| x * k)));
    println!("{}", block(by_ref(plain))); println!("{}", block(by_ref(plain as fn(u32) -> _))); println!("{}", block(by_ref(|x| async move { x + 7 })));
    println!("{}", block(retry(async |i| if i < 2 { Err(format!("e{i}")) } else { Ok(i as u8) })));
    println!("{:?}", block(by_once(async || { let v: Vec<u8> = "7,8".split(',').map(|x| x.parse()).collect::<Result<_, _>>()?; Ok::<_, std::num::ParseIntError>(v) })));
}
