use std::cell::{Cell, RefCell};
use std::sync::atomic::{AtomicUsize, Ordering};
static DROPS: AtomicUsize = AtomicUsize::new(0);
struct Guard(usize, bool);
impl Guard {
    fn condition(&self) -> bool {
        self.1
    }
}
impl Drop for Guard {
    fn drop(&mut self) {
        DROPS.fetch_add(self.0, Ordering::SeqCst);
    }
}
fn dropped() -> usize {
    DROPS.load(Ordering::SeqCst)
}

fn main() {
    let value = RefCell::new(vec![7]);
    if matches!(value.borrow().first(), Some(_)) {
        value.borrow_mut().clear();
    }
    assert!(value.borrow().is_empty());
    if Guard(1, true).condition() {
        assert_eq!(dropped(), 1);
    }
    if Guard(2, false).condition() {
        panic!("wrong branch");
    } else {
        assert_eq!(dropped(), 3);
    }
    let both = Guard(4, true).condition() && {
        assert_eq!(dropped(), 7);
        Guard(8, true).condition()
    };
    assert!(both);
    assert_eq!(dropped(), 15);
    let either = Guard(16, false).condition() || {
        assert_eq!(dropped(), 31);
        Guard(32, true).condition()
    };
    assert!(either);
    assert_eq!(dropped(), 63);
    assert!(!(false && Guard(1000, true).condition()));
    assert!(true || Guard(1000, true).condition());
    assert_eq!(dropped(), 63);
    let count = Cell::new(0);
    while Guard(1, count.get() < 3).condition() {
        assert_eq!(dropped(), 64 + count.get());
        count.set(count.get() + 1);
    }
    assert_eq!(dropped(), 67);
    match 7 {
        7 if Guard(1, true).condition() => assert_eq!(dropped(), 68),
        _ => panic!("guard did not match"),
    }
    // A named owner must survive its borrowed condition.
    let owner = Guard(128, true);
    if owner.condition() {
        assert_eq!(dropped(), 68);
    }
    drop(owner);
    assert_eq!(dropped(), 196);
    // Pattern scrutinees retain the guard while bound references are in use.
    let text = RefCell::new(Some("kept".to_string()));
    if let Some(value) = text.borrow().as_ref() {
        assert_eq!(value, "kept");
        assert!(text.try_borrow_mut().is_err());
    }
    text.borrow_mut().take();
    println!("condition temporary scopes ok");
}
