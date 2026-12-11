use core::future::Future;
use core::pin::Pin;
use core::sync::atomic::{AtomicUsize, Ordering};
use core::task::{Context, Poll, Waker};
static CALLS: AtomicUsize = AtomicUsize::new(0);
struct Pause(u32);
impl Future for Pause {
    type Output = u32;
    fn poll(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<u32> {
        if self.0 < 2 {
            self.0 += 1;
            cx.waker().wake_by_ref();
            Poll::Pending
        } else {
            Poll::Ready(7)
        }
    }
}
async fn compute() -> u32 {
    CALLS.fetch_add(1, Ordering::SeqCst);
    let first = Pause(0).await;
    CALLS.fetch_add(10, Ordering::SeqCst);
    first + Pause(0).await
}
fn main() {
    let waker = Waker::noop();
    let mut context = Context::from_waker(waker);
    let mut future = compute();
    println!("lazy {}", CALLS.load(Ordering::SeqCst));
    let mut pinned = unsafe { Pin::new_unchecked(&mut future) };
    for _ in 0..5 {
        match pinned.as_mut().poll(&mut context) {
            Poll::Pending => println!("pending {}", CALLS.load(Ordering::SeqCst)),
            Poll::Ready(value) => println!("ready {} {}", value, CALLS.load(Ordering::SeqCst)),
        }
    }
}
