use core::future::Future;
use core::pin::Pin;
use core::sync::atomic::{AtomicUsize, Ordering};
use core::task::{Context, Poll, Waker};
static DROPS: AtomicUsize = AtomicUsize::new(0);
struct Token(usize);
impl Drop for Token {
    fn drop(&mut self) {
        DROPS.fetch_add(1, Ordering::SeqCst);
    }
}
struct Pause(bool);
impl Future for Pause {
    type Output = ();
    fn poll(mut self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<()> {
        if self.0 {
            Poll::Ready(())
        } else {
            self.0 = true;
            Poll::Pending
        }
    }
}
fn consume(values: [Token; 2]) -> usize {
    let result = values[0].0 + values[1].0;
    core::mem::drop(values);
    result
}
fn buffer(bytes: [u8; 8192]) -> usize {
    std::hint::black_box(bytes)[0] as usize
}
async fn compact() -> usize {
    let a = consume([Token(3), Token(7)]);
    let b = buffer([1; 8192]);
    Pause(false).await;
    a + b
}
fn main() {
    let mut future = compact();
    println!("compact {}", core::mem::size_of_val(&future) < 512);
    let mut cx = Context::from_waker(Waker::noop());
    let mut pinned = unsafe { Pin::new_unchecked(&mut future) };
    assert!(matches!(pinned.as_mut().poll(&mut cx), Poll::Pending));
    println!("pending {}", DROPS.load(Ordering::SeqCst));
    match pinned.as_mut().poll(&mut cx) {
        Poll::Ready(value) => println!("ready {} {}", value, DROPS.load(Ordering::SeqCst)),
        Poll::Pending => panic!("did not complete"),
    }
    core::mem::drop(future);
}
