use core::future::Future;
use core::pin::Pin;
use core::sync::atomic::{AtomicUsize, Ordering};
use core::task::{Context, Poll, RawWaker, RawWakerVTable, Waker};
static DROPS: AtomicUsize = AtomicUsize::new(0);
static STEPS: AtomicUsize = AtomicUsize::new(0);
static WAKE_A: AtomicUsize = AtomicUsize::new(0);
static WAKE_B: AtomicUsize = AtomicUsize::new(0);
struct Token(u32);
impl Drop for Token {
    fn drop(&mut self) {
        DROPS.fetch_add(1, Ordering::SeqCst);
    }
}
struct Pause(bool);
impl Future for Pause {
    type Output = ();
    fn poll(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<()> {
        if self.0 {
            Poll::Ready(())
        } else {
            self.0 = true;
            cx.waker().wake_by_ref();
            Poll::Pending
        }
    }
}
unsafe fn clone_waker(data: *const ()) -> RawWaker {
    RawWaker::new(data, &VTABLE)
}
unsafe fn wake(data: *const ()) {
    unsafe { &*(data as *const AtomicUsize) }.fetch_add(1, Ordering::SeqCst);
}
unsafe fn no_drop(_: *const ()) {}
static VTABLE: RawWakerVTable = RawWakerVTable::new(clone_waker, wake, wake, no_drop);
fn waker(counter: &'static AtomicUsize) -> Waker {
    unsafe { Waker::from_raw(RawWaker::new(counter as *const _ as *const (), &VTABLE)) }
}
fn drive<F: Future>(future: F) -> F::Output {
    let mut future = future;
    let wa = waker(&WAKE_A);
    let wb = waker(&WAKE_B);
    let mut ca = Context::from_waker(&wa);
    let mut cb = Context::from_waker(&wb);
    let mut first = true;
    loop {
        let result =
            unsafe { Pin::new_unchecked(&mut future) }.poll(if first { &mut ca } else { &mut cb });
        first = false;
        if let Poll::Ready(output) = result {
            core::mem::drop(future);
            return output;
        }
    }
}
async fn identity<T>(value: T) -> T {
    Pause(false).await;
    value
}
async fn nested() -> u32 {
    let mut values = [3u32, 9];
    let reference = &mut values[1];
    Pause(false).await;
    *reference += 1;
    let token = identity(Token(*reference)).await;
    let answer = token.0;
    core::mem::drop(token);
    for _ in 0..3 {
        Pause(false).await;
        STEPS.fetch_add(1, Ordering::SeqCst);
    }
    answer
}
async fn failed() -> Result<u32, u32> {
    let value: Result<u32, u32> = identity(Err(17)).await;
    let value = value?;
    STEPS.fetch_add(100, Ordering::SeqCst);
    Ok(value)
}
fn main() {
    println!(
        "nested {} drops {}",
        drive(nested()),
        DROPS.load(Ordering::SeqCst)
    );
    println!(
        "steps {} wakes {} {}",
        STEPS.load(Ordering::SeqCst),
        WAKE_A.load(Ordering::SeqCst),
        WAKE_B.load(Ordering::SeqCst)
    );
    match drive(failed()) {
        Ok(v) => println!("ok {}", v),
        Err(e) => println!("error {}", e),
    }
    let capture = Token(23);
    let future = async move {
        Pause(false).await;
        capture
    };
    let wa = waker(&WAKE_A);
    let mut cx = Context::from_waker(&wa);
    let mut future = future;
    assert!(matches!(
        unsafe { Pin::new_unchecked(&mut future) }.poll(&mut cx),
        Poll::Pending
    ));
    core::mem::drop(future);
    println!(
        "cancel drops {} steps {}",
        DROPS.load(Ordering::SeqCst),
        STEPS.load(Ordering::SeqCst)
    );
    let pair = (Token(31), Token(47));
    let mut partial = async move {
        let first = pair.0;
        Pause(false).await;
        core::mem::drop(first);
        core::mem::drop(pair.1);
    };
    assert!(matches!(
        unsafe { Pin::new_unchecked(&mut partial) }.poll(&mut cx),
        Poll::Pending
    ));
    core::mem::drop(partial);
    println!("partial drops {}", DROPS.load(Ordering::SeqCst));
    let mut completed = async move {
        let _owned = Token(59);
        Pause(false).await;
        7u32
    };
    assert!(matches!(
        unsafe { Pin::new_unchecked(&mut completed) }.poll(&mut cx),
        Poll::Pending
    ));
    assert!(matches!(
        unsafe { Pin::new_unchecked(&mut completed) }.poll(&mut cx),
        Poll::Ready(7)
    ));
    println!("completion drops {}", DROPS.load(Ordering::SeqCst));
    core::mem::drop(completed);
    println!("after completion drops {}", DROPS.load(Ordering::SeqCst));
    let capture = Token(61);
    let unpolled = async move { capture };
    core::mem::drop(unpolled);
    println!("unpolled drops {}", DROPS.load(Ordering::SeqCst));
    let value: Result<(Token, Token), Token> = Ok((Token(67), Token(71)));
    let mut partial_enum = async move {
        if let Ok((first, second)) = value {
            core::mem::drop(first);
            Pause(false).await;
            core::mem::drop(second);
        }
    };
    assert!(matches!(
        unsafe { Pin::new_unchecked(&mut partial_enum) }.poll(&mut cx),
        Poll::Pending
    ));
    core::mem::drop(partial_enum);
    println!("enum drops {}", DROPS.load(Ordering::SeqCst));
}
