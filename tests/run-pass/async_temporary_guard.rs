use std::future::{pending, Future};
use std::pin::pin;
use std::sync::Mutex;
use std::task::{Context, Poll, Waker};

fn sync(lock: &Mutex<String>) {
    let cloned = lock.lock().unwrap().clone();
    assert_eq!(cloned, "value");
    assert!(
        lock.try_lock().is_ok(),
        "sync temporary guard remains locked"
    );
}
async fn asynchronous(lock: &Mutex<String>) {
    let cloned = lock.lock().unwrap().clone();
    assert_eq!(cloned, "value");
    assert!(
        lock.try_lock().is_ok(),
        "async temporary guard remains locked"
    );
    pending::<()>().await;
}
fn main() {
    let lock = Mutex::new("value".to_string());
    sync(&lock);
    let mut future = pin!(asynchronous(&lock));
    assert_eq!(
        future
            .as_mut()
            .poll(&mut Context::from_waker(Waker::noop())),
        Poll::Pending
    );
    assert!(lock.try_lock().is_ok());
}
