use std::cell::{Cell, RefCell};
use std::rc::Rc;
use std::sync::atomic::{AtomicUsize, Ordering};

static DROPS: AtomicUsize = AtomicUsize::new(0);
static LATE_DROPS: AtomicUsize = AtomicUsize::new(0);

struct Guard(std::thread::ThreadId);
impl Drop for Guard {
    fn drop(&mut self) {
        assert!(OWNER.try_with(|_| ()).is_err());
        // No-Drop TLS remains alive while other keys' destructors execute.
        assert_eq!(MARKER.get(), 42);
        assert_eq!(self.0, std::thread::current().id());
        LATE.with(|_| ());
        DROPS.fetch_add(1, Ordering::SeqCst);
    }
}
struct Late;
impl Drop for Late {
    fn drop(&mut self) {
        assert!(LATE.try_with(|_| ()).is_err());
        assert!(OWNER.try_with(|_| ()).is_err());
        assert_eq!(MARKER.get(), 42);
        LATE_DROPS.fetch_add(1, Ordering::SeqCst);
    }
}

std::thread_local! {
    static MARKER: Cell<u32> = const { Cell::new(0) };
    static NESTED: Cell<u32> = Cell::new(MARKER.get() + 1);
    static OWNER: Guard = Guard(std::thread::current().id());
    static LATE: Late = Late;
    static LOCAL_RC: RefCell<Rc<String>> = RefCell::new(Rc::new("thread-owned".to_string()));
    static SET_CELL: Cell<u32> = panic!("Cell::set must bypass this initializer");
    static SET_REF: RefCell<String> = panic!("RefCell::set must bypass this initializer");
}

fn exercise() -> std::thread::ThreadId {
    assert_eq!(MARKER.get(), 0);
    assert_eq!(NESTED.get(), 1);
    MARKER.set(42);
    OWNER.with(|_| ());
    MARKER.with(|cell| MARKER.with(|again| assert!(std::ptr::eq(cell, again))));
    LOCAL_RC.with_borrow(|value| {
        assert_eq!(value.as_str(), "thread-owned");
        assert_eq!(Rc::strong_count(value), 1);
    });
    SET_CELL.set(7);
    SET_CELL.set(8);
    assert_eq!(SET_CELL.replace(9), 8);
    assert_eq!(SET_CELL.take(), 9);
    SET_REF.set("first".to_string());
    SET_REF.set("second".to_string());
    assert_eq!(SET_REF.replace("third".to_string()), "second");
    assert_eq!(SET_REF.take(), "third");
    std::thread::current().id()
}

fn main() {
    let mut ids = Vec::new();
    for count in 1..=8 {
        let handle = std::thread::spawn(exercise);
        let expected = handle.thread().id();
        let id = handle.join().unwrap();
        assert_eq!(id, expected);
        assert!(!ids.contains(&id), "Rust thread IDs must not be recycled");
        ids.push(id);
        assert_eq!(DROPS.load(Ordering::SeqCst), count);
        assert_eq!(LATE_DROPS.load(Ordering::SeqCst), count);
    }
    let handles: Vec<_> = (0..8).map(|_| std::thread::spawn(exercise)).collect();
    for handle in handles {
        handle.join().unwrap();
    }
    assert_eq!(DROPS.load(Ordering::SeqCst), 16);
    assert_eq!(LATE_DROPS.load(Ordering::SeqCst), 16);
    println!("thread local lifecycle ok");
}
