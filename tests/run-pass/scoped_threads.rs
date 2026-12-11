use std::sync::{
    Mutex,
    atomic::{AtomicUsize, Ordering},
};
fn main() {
    let text = String::from("borrowed thread input");
    let count = AtomicUsize::new(0);
    let values = Mutex::new(Vec::new());
    let parent = std::thread::current().id();
    std::thread::scope(|scope| {
        let a = scope.spawn(|| {
            assert_ne!(std::thread::current().id(), parent);
            assert_eq!(text.len(), 21);
            scope.spawn(|| {
                count.fetch_add(1, Ordering::SeqCst);
            });
            values.lock().unwrap().push(42);
            text.as_str()
        });
        assert_ne!(a.thread().id(), parent);
        assert_eq!(a.join().unwrap(), "borrowed thread input");
        // The scope retains ownership of the OS join even if the handle leaks.
        std::mem::forget(scope.spawn(|| {
            count.fetch_add(1, Ordering::SeqCst);
        }));
        for _ in 0..16 {
            scope.spawn(|| {
                count.fetch_add(1, Ordering::SeqCst);
            });
        }
    });
    assert_eq!(count.load(Ordering::SeqCst), 18);
    assert_eq!(*values.lock().unwrap(), vec![42]);
    println!("scoped threads ok");
}
