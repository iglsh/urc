use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, LazyLock};

static CALLS: AtomicUsize = AtomicUsize::new(0);
static VALUE: LazyLock<String> = LazyLock::new(|| {
    CALLS.fetch_add(1, Ordering::SeqCst);
    "shared lazy value".to_string()
});

struct Counted(Arc<AtomicUsize>);
impl Drop for Counted {
    fn drop(&mut self) {
        self.0.fetch_add(1, Ordering::SeqCst);
    }
}

fn main() {
    let threads: Vec<_> = (0..8)
        .map(|_| {
            std::thread::spawn(|| {
                assert_eq!(LazyLock::force(&VALUE), "shared lazy value");
                assert_eq!(VALUE.len(), 17);
            })
        })
        .collect();
    for thread in threads {
        thread.join().unwrap();
    }
    assert_eq!(CALLS.load(Ordering::SeqCst), 1);

    let dropped = Arc::new(AtomicUsize::new(0));
    let capture = Counted(dropped.clone());
    let untouched = LazyLock::new(move || {
        let _capture = capture;
        42
    });
    assert_eq!(dropped.load(Ordering::SeqCst), 0);
    assert_eq!(format!("{untouched:?}"), "LazyLock(<uninit>)");
    drop(untouched);
    assert_eq!(dropped.load(Ordering::SeqCst), 1);

    let capture = Counted(dropped.clone());
    let initialized = LazyLock::new(move || capture);
    LazyLock::force(&initialized);
    assert_eq!(dropped.load(Ordering::SeqCst), 1);
    drop(initialized);
    assert_eq!(dropped.load(Ordering::SeqCst), 2);

    // The initializer needs Send, but not Sync (Cell is deliberately !Sync).
    let cell = std::cell::Cell::new(40);
    let value = Arc::new(LazyLock::new(move || cell.get() + 2));
    let other = value.clone();
    assert_eq!(std::thread::spawn(move || **other).join().unwrap(), 42);
    assert_eq!(**value, 42);

    let default = LazyLock::<Vec<u8>>::default();
    assert!(default.is_empty());
    assert_eq!(format!("{default:?}"), "LazyLock([])");
    println!("lazy lock ok");
}
