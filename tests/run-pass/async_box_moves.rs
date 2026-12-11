use std::alloc::{GlobalAlloc, Layout, System};
use std::future::{Future, poll_fn};
use std::pin::Pin;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::task::{Context, Poll, Waker};

struct Counting;
#[global_allocator]
static ALLOCATOR: Counting = Counting;
static FREES: AtomicUsize = AtomicUsize::new(0);
static DROPS: AtomicUsize = AtomicUsize::new(0);

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc(layout) }
    }
    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        FREES.fetch_add(1, Relaxed);
        unsafe { System.dealloc(pointer, layout) }
    }
}

struct Guard(u32);
impl Drop for Guard {
    fn drop(&mut self) {
        DROPS.fetch_add(1, Relaxed);
    }
}

async fn take_all(boxed: Box<Guard>) {
    let owned = *boxed;
    assert_eq!(owned.0, 42);
    drop(owned);
    poll_fn(|_| Poll::<()>::Pending).await;
}

async fn take_field() {
    let boxed = Box::new((Guard(1), Guard(2)));
    drop(boxed.0);
    poll_fn(|_| Poll::<()>::Pending).await;
}

fn poll_once<F: Future<Output = ()>>(future: &mut F) {
    let mut context = Context::from_waker(Waker::noop());
    assert!(matches!(
        unsafe { Pin::new_unchecked(future) }.poll(&mut context),
        Poll::Pending
    ));
}

fn main() {
    let frees = FREES.load(Relaxed);
    let mut all = take_all(Box::new(Guard(42)));
    poll_once(&mut all);
    assert_eq!(DROPS.load(Relaxed), 1);
    drop(all);
    assert_eq!(DROPS.load(Relaxed), 1);
    assert_eq!(FREES.load(Relaxed), frees + 1);

    let mut field = take_field();
    poll_once(&mut field);
    assert_eq!(DROPS.load(Relaxed), 2);
    drop(field);
    assert_eq!(DROPS.load(Relaxed), 3);
    assert_eq!(FREES.load(Relaxed), frees + 2);

    drop(take_all(Box::new(Guard(42))));
    assert_eq!(DROPS.load(Relaxed), 4);
    assert_eq!(FREES.load(Relaxed), frees + 3);
}
