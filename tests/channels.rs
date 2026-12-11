//! Runs the bundled channel algorithm on the host's synchronization primitives.
extern crate alloc as alloc_crate;
mod sync {
    pub use std::sync::{Arc, Condvar, Mutex};
}
mod time {
    pub use std::time::{Duration, Instant};
}
#[path = "../library/std/src/sync/mpsc.rs"]
mod mpsc;

use std::time::Duration;

#[test]
fn queue_order_clones_and_disconnect() {
    let (tx, rx) = mpsc::channel();
    let second = tx.clone();
    tx.send(1).unwrap();
    second.send(2).unwrap();
    drop(tx);
    drop(second);
    assert_eq!(rx.recv(), Ok(1));
    assert_eq!(rx.try_recv(), Ok(2));
    assert_eq!(rx.recv(), Err(mpsc::RecvError));
    assert_eq!(rx.try_recv(), Err(mpsc::TryRecvError::Disconnected));
}

#[test]
fn timeout_and_notification() {
    let (tx, rx) = mpsc::channel();
    assert_eq!(rx.try_recv(), Err(mpsc::TryRecvError::Empty));
    assert_eq!(
        rx.recv_timeout(Duration::from_millis(1)),
        Err(mpsc::RecvTimeoutError::Timeout)
    );
    let worker = std::thread::spawn(move || tx.send(7).unwrap());
    assert_eq!(rx.recv_timeout(Duration::from_secs(2)), Ok(7));
    worker.join().unwrap();
    assert_eq!(
        rx.recv_timeout(Duration::ZERO),
        Err(mpsc::RecvTimeoutError::Disconnected)
    );
}

#[test]
fn try_send_distinguishes_full_and_disconnected() {
    let (tx, rx) = mpsc::sync_channel(1);
    assert_eq!(tx.try_send(1), Ok(()));
    assert_eq!(tx.try_send(2), Err(mpsc::TrySendError::Full(2)));
    assert_eq!(rx.recv(), Ok(1));
    assert_eq!(tx.try_send(2), Ok(()));
    drop(rx);
    assert_eq!(tx.try_send(3), Err(mpsc::TrySendError::Disconnected(3)));
}

#[test]
fn try_send_rendezvous_requires_a_waiting_receiver() {
    let (tx, rx) = mpsc::sync_channel(0);
    assert_eq!(tx.try_send(1), Err(mpsc::TrySendError::Full(1)));
    let receiver = std::thread::spawn(move || rx.recv_timeout(Duration::from_secs(2)));
    let started = std::time::Instant::now();
    loop {
        match tx.try_send(2) {
            Ok(()) => break,
            Err(mpsc::TrySendError::Full(2)) if started.elapsed() < Duration::from_secs(2) => {
                std::thread::yield_now();
            }
            other => panic!("rendezvous failed: {other:?}"),
        }
    }
    assert_eq!(receiver.join().unwrap(), Ok(2));
}

#[test]
fn bounded_and_rendezvous_channels() {
    for bound in [0, 1, 4] {
        let (tx, rx) = mpsc::sync_channel(bound);
        let worker = std::thread::spawn(move || {
            for value in 0..100 {
                tx.send(value).unwrap();
            }
        });
        for value in 0..100 {
            assert_eq!(rx.recv_timeout(Duration::from_secs(2)), Ok(value));
        }
        worker.join().unwrap();
        assert_eq!(rx.recv(), Err(mpsc::RecvError));
    }
}

#[test]
fn dropped_receiver_returns_the_unsent_value() {
    let (tx, rx) = mpsc::channel();
    drop(rx);
    assert_eq!(tx.send(String::from("unsent")).unwrap_err().0, "unsent");
    let (tx, rx) = mpsc::sync_channel(0);
    let worker = std::thread::spawn(move || tx.send(String::from("rendezvous")));
    drop(rx);
    assert_eq!(worker.join().unwrap().unwrap_err().0, "rendezvous");
}

#[test]
fn concurrent_rendezvous_senders_receive_individual_acknowledgements() {
    let (tx, rx) = mpsc::sync_channel(0);
    let workers: Vec<_> = (0..8)
        .map(|value| {
            let tx = tx.clone();
            std::thread::spawn(move || {
                tx.send(value).unwrap();
            })
        })
        .collect();
    drop(tx);
    let mut received = Vec::new();
    for _ in 0..8 {
        received.push(rx.recv_timeout(Duration::from_secs(2)).unwrap());
    }
    received.sort();
    assert_eq!(received, (0..8).collect::<Vec<_>>());
    for worker in workers {
        worker.join().unwrap();
    }
}

#[test]
fn rendezvous_disconnect_preserves_each_senders_value() {
    let (tx, rx) = mpsc::sync_channel(0);
    let workers: Vec<_> = (0..8)
        .map(|value| {
            let tx = tx.clone();
            std::thread::spawn(move || (value, tx.send(value)))
        })
        .collect();
    drop(tx);
    let delivered = rx.recv_timeout(Duration::from_secs(2)).unwrap();
    drop(rx);
    for worker in workers {
        let (value, result) = worker.join().unwrap();
        if value == delivered {
            assert!(result.is_ok());
        } else {
            assert_eq!(result.unwrap_err().0, value);
        }
    }
}
