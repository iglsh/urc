use std::sync::atomic::{AtomicUsize, Ordering};
static DROPS: AtomicUsize = AtomicUsize::new(0);
struct Guard(usize);
impl Drop for Guard {
    fn drop(&mut self) {
        DROPS.fetch_add(self.0, Ordering::SeqCst);
    }
}
struct Pair {
    first: Guard,
    second: Guard,
}
#[derive(Debug)]
struct BoxGuard;
impl Drop for BoxGuard {
    fn drop(&mut self) {
        DROPS.fetch_add(1, Ordering::SeqCst);
    }
}
struct Owner {
    leaf: Guard,
}
impl Drop for Owner {
    fn drop(&mut self) {}
}
fn consume(_: Guard) {}
fn early() {
    let _guard = Guard(8);
    return;
}
fn main() {
    {
        let _guard = Guard(1);
    }
    assert_eq!(DROPS.load(Ordering::SeqCst), 1);
    let guard = Guard(2);
    consume(guard);
    assert_eq!(DROPS.load(Ordering::SeqCst), 3);
    {
        let pair = Pair {
            first: Guard(4),
            second: Guard(16),
        };
        consume(pair.first);
    }
    assert_eq!(DROPS.load(Ordering::SeqCst), 23);
    early();
    assert_eq!(DROPS.load(Ordering::SeqCst), 31);
    for _ in 0..3 {
        let _guard = Guard(1);
        continue;
    }
    assert_eq!(DROPS.load(Ordering::SeqCst), 34);
    loop {
        let _guard = Guard(2);
        break;
    }
    assert_eq!(DROPS.load(Ordering::SeqCst), 36);
    {
        let mut guard = Guard(4);
        guard = Guard(8);
        core::hint::black_box(&guard);
    }
    assert_eq!(DROPS.load(Ordering::SeqCst), 48);
    Guard(16);
    assert_eq!(DROPS.load(Ordering::SeqCst), 64);
    {
        let mut guard = Guard(32);
        guard.0 = 64;
        core::hint::black_box(&guard);
    }
    assert_eq!(DROPS.load(Ordering::SeqCst), 128);
    {
        let mut owner = Owner { leaf: Guard(1) };
        owner.leaf = Guard(2);
    }
    assert_eq!(DROPS.load(Ordering::SeqCst), 131);
    let mutex = std::sync::Mutex::new(0);
    {
        let mut guard = mutex.lock().unwrap();
        *guard = 7;
    }
    assert_eq!(*mutex.try_lock().unwrap(), 7);
    mutex.lock().unwrap();
    assert!(mutex.try_lock().is_ok());
    let copied = *mutex.lock().unwrap();
    assert_eq!(copied, 7);
    assert!(mutex.try_lock().is_ok());
    let reference = &String::from("held");
    assert_eq!(reference.as_str(), "held");
    drop(Box::new(Guard(4)));
    assert_eq!(DROPS.load(Ordering::SeqCst), 135);
    let boxed: Box<dyn core::fmt::Debug> = Box::new(BoxGuard);
    drop(boxed);
    assert_eq!(DROPS.load(Ordering::SeqCst), 136);
    println!("scope guards ok");
}
