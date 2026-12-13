use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, mpsc};
use std::thread;
use std::time::{Duration, Instant};

static DESTROYED: AtomicUsize = AtomicUsize::new(0);
struct AtExit(thread::ThreadId);
impl Drop for AtExit {
    fn drop(&mut self) {
        let current = thread::current();
        assert_eq!(current.id(), self.0);
        assert_eq!(current.name(), Some("park-worker"));
        current.unpark();
        thread::park_timeout(Duration::from_secs(u64::MAX));
        DESTROYED.fetch_add(1, Ordering::SeqCst);
    }
}
thread_local! { static AT_EXIT: AtExit = AtExit(thread::current().id()); }

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn assert_os_name(expected: &[u8]) {
    unsafe extern "C" {
        fn pthread_self() -> usize;
        fn pthread_getname_np(thread: usize, name: *mut u8, len: usize) -> i32;
    }

    let mut name = [0; 64];
    let status = unsafe { pthread_getname_np(pthread_self(), name.as_mut_ptr(), name.len()) };
    assert_eq!(status, 0);
    let len = name.iter().position(|byte| *byte == 0).unwrap();
    assert_eq!(&name[..len], expected);
}

fn wait_for_timeout() {
    // park_timeout may return spuriously. Retry a controlled wait rather than
    // requiring every individual call to use up its entire timeout.
    for _ in 0..16 {
        let start = Instant::now();
        thread::park_timeout(Duration::from_millis(20));
        if start.elapsed() >= Duration::from_millis(10) {
            return;
        }
    }
    panic!("parking never waited without a token");
}

#[inline(never)]
fn scoped_stack_work(depth: usize) -> usize {
    let mut bytes = std::hint::black_box([7u8; 8192]);
    let nested = if depth == 0 {
        0
    } else {
        scoped_stack_work(depth - 1)
    };
    std::hint::black_box(&mut bytes);
    nested + bytes[depth] as usize
}

fn main() {
    if std::env::args().nth(1).as_deref() == Some("null-name") {
        thread::Builder::new()
            .name("invalid\0name".into())
            .spawn(|| ())
            .unwrap();
        println!("a null byte in a thread name was accepted");
        return;
    }
    assert_eq!(thread::current().name(), Some("main"));
    let me = thread::current();
    me.unpark();
    // A pending token must be consumed even by a zero-duration park.
    thread::park_timeout(Duration::ZERO);
    wait_for_timeout();
    me.unpark();
    thread::park_timeout(Duration::from_secs(u64::MAX));
    me.unpark();
    thread::park();
    let mut coalesced = false;
    for _ in 0..8 {
        me.unpark();
        me.unpark();
        thread::park();
        let start = Instant::now();
        thread::park_timeout(Duration::from_millis(20));
        coalesced |= start.elapsed() >= Duration::from_millis(10);
    }
    assert!(coalesced, "unpark accumulated more than one token");

    let (ready_tx, ready_rx) = mpsc::channel();
    let phase = Arc::new(AtomicUsize::new(0));
    let worker_phase = phase.clone();
    let handle = thread::Builder::new()
        .name("park-worker".into())
        .spawn(move || {
            let own_handle = thread::current();
            assert_eq!(own_handle.name(), Some("park-worker"));
            #[cfg(any(target_os = "linux", target_os = "macos"))]
            assert_os_name(b"park-worker");
            AT_EXIT.with(|_| ());
            ready_tx.send(own_handle.clone()).unwrap();
            for turn in 1..=256 {
                while worker_phase.load(Ordering::Acquire) != turn {
                    thread::park_timeout(Duration::from_secs(u64::MAX));
                }
                worker_phase.store(turn + 256, Ordering::Release);
            }
            own_handle
        })
        .unwrap();
    let worker = ready_rx.recv().unwrap();
    assert_eq!(worker.id(), handle.thread().id());
    assert_eq!(handle.thread().name(), Some("park-worker"));
    for turn in 1..=256 {
        phase.store(turn, Ordering::Release);
        worker.unpark();
        while phase.load(Ordering::Acquire) != turn + 256 {
            thread::yield_now();
        }
    }
    let retained = handle.join().unwrap();
    assert_eq!(DESTROYED.load(Ordering::SeqCst), 1);
    assert_eq!(retained.id(), worker.id());
    assert_eq!(retained.name(), Some("park-worker"));
    retained.unpark();
    worker.clone().unpark();

    let (wake_tx, wake_rx) = mpsc::channel();
    let done = Arc::new(AtomicUsize::new(0));
    let worker_done = done.clone();
    let delayed = thread::spawn(move || {
        wake_tx.send(thread::current()).unwrap();
        while worker_done.load(Ordering::Acquire) == 0 {
            thread::park();
        }
    });
    let parked = wake_rx.recv().unwrap();
    assert_eq!(parked.name(), None);
    thread::sleep(Duration::from_millis(20));
    done.store(1, Ordering::Release);
    parked.unpark();
    delayed.join().unwrap();

    for name in [
        "",
        "12345678901234🦀 with a name much longer than the platform thread-name limit",
    ] {
        let expected = name.to_string();
        let worker_name = expected.clone();
        let handle = thread::Builder::new()
            .name(expected.clone())
            .spawn(move || {
                assert_eq!(thread::current().name(), Some(worker_name.as_str()));
                #[cfg(any(target_os = "linux", target_os = "macos"))]
                {
                    let bytes = worker_name.as_bytes();
                    let limit = if cfg!(target_os = "linux") { 15 } else { 63 };
                    assert_os_name(&bytes[..bytes.len().min(limit)]);
                }
            })
            .unwrap();
        assert_eq!(handle.thread().name(), Some(expected.as_str()));
        let cloned = handle.thread().clone();
        handle.join().unwrap();
        assert_eq!(cloned.name(), Some(expected.as_str()));
        cloned.unpark();
    }
    thread::scope(|scope| {
        let handle = thread::Builder::new()
            .name("scoped-worker".into())
            .stack_size(32 * 1024 * 1024)
            .spawn_scoped(scope, || {
                assert_eq!(thread::current().name(), Some("scoped-worker"));
                #[cfg(any(target_os = "linux", target_os = "macos"))]
                assert_os_name(b"scoped-worker");
                assert_eq!(scoped_stack_work(256), 257 * 7);
                thread::current()
            })
            .unwrap();
        assert_eq!(handle.thread().name(), Some("scoped-worker"));
        let retained = handle.join().unwrap();
        retained.unpark();
        assert_eq!(retained.name(), Some("scoped-worker"));
        assert!(
            thread::Builder::new()
                .stack_size(usize::MAX)
                .spawn_scoped(scope, || ())
                .is_err()
        );
    });
    println!("thread parking ok");
}
