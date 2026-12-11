//! Shared queue implementation for synchronous and asynchronous channels.
use crate::sync::{Arc, Condvar, Mutex};
use crate::time::{Duration, Instant};
use alloc_crate::collections::VecDeque;
use core::cell::Cell;
use core::fmt;
use core::marker::PhantomData;
use core::sync::atomic::{AtomicBool, Ordering};

struct Message<T> {
    value: T,
    received: Arc<AtomicBool>,
}
struct State<T> {
    queue: VecDeque<Message<T>>,
    senders: usize,
    receiver: bool,
    receiver_waiting: bool,
    bound: Option<usize>,
}
struct Shared<T> {
    state: Mutex<State<T>>,
    available: Condvar,
    space: Condvar,
}
pub struct Sender<T> {
    shared: Arc<Shared<T>>,
}
pub struct SyncSender<T> {
    shared: Arc<Shared<T>>,
}
pub struct Receiver<T> {
    shared: Arc<Shared<T>>,
    not_sync: PhantomData<Cell<()>>,
}

impl<T> fmt::Debug for Sender<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Sender { .. }")
    }
}
impl<T> fmt::Debug for SyncSender<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("SyncSender { .. }")
    }
}
impl<T> fmt::Debug for Receiver<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Receiver { .. }")
    }
}

fn shared<T>(bound: Option<usize>) -> Arc<Shared<T>> {
    Arc::new(Shared {
        state: Mutex::new(State {
            queue: VecDeque::new(),
            senders: 1,
            receiver: true,
            receiver_waiting: false,
            bound,
        }),
        available: Condvar::new(),
        space: Condvar::new(),
    })
}
pub fn channel<T>() -> (Sender<T>, Receiver<T>) {
    let shared = shared(None);
    (
        Sender {
            shared: shared.clone(),
        },
        Receiver {
            shared,
            not_sync: PhantomData,
        },
    )
}
pub fn sync_channel<T>(bound: usize) -> (SyncSender<T>, Receiver<T>) {
    let shared = shared(Some(bound));
    (
        SyncSender {
            shared: shared.clone(),
        },
        Receiver {
            shared,
            not_sync: PhantomData,
        },
    )
}

fn send<T>(shared: &Shared<T>, value: T) -> Result<(), SendError<T>> {
    let mut state = shared.state.lock().unwrap();
    while state.receiver
        && state
            .bound
            .is_some_and(|bound| state.queue.len() >= bound.max(1))
    {
        state = shared.space.wait(state).unwrap();
    }
    if !state.receiver {
        return Err(SendError(value));
    }
    let received = Arc::new(AtomicBool::new(false));
    state.queue.push_back(Message {
        value,
        received: received.clone(),
    });
    shared.available.notify_one();
    if state.bound == Some(0) {
        while !received.load(Ordering::Acquire) && state.receiver {
            state = shared.space.wait(state).unwrap();
        }
        if !received.load(Ordering::Acquire) {
            let index = state
                .queue
                .iter()
                .position(|message| Arc::ptr_eq(&message.received, &received))
                .unwrap();
            return Err(SendError(state.queue.remove(index).unwrap().value));
        }
    }
    Ok(())
}
fn disconnect_sender<T>(shared: &Shared<T>) {
    shared.state.lock().unwrap().senders -= 1;
    shared.available.notify_all();
}
impl<T> Sender<T> {
    pub fn send(&self, value: T) -> Result<(), SendError<T>> {
        send(&self.shared, value)
    }
}
impl<T> SyncSender<T> {
    pub fn send(&self, value: T) -> Result<(), SendError<T>> {
        send(&self.shared, value)
    }

    pub fn try_send(&self, value: T) -> Result<(), TrySendError<T>> {
        let mut state = self.shared.state.lock().unwrap();
        if !state.receiver {
            return Err(TrySendError::Disconnected(value));
        }
        let bound = state.bound.unwrap();
        let full = if bound == 0 {
            !state.receiver_waiting || !state.queue.is_empty()
        } else {
            state.queue.len() >= bound
        };
        if full {
            return Err(TrySendError::Full(value));
        }
        state.queue.push_back(Message {
            value,
            received: Arc::new(AtomicBool::new(false)),
        });
        self.shared.available.notify_one();
        Ok(())
    }
}
impl<T> Clone for Sender<T> {
    fn clone(&self) -> Self {
        self.shared.state.lock().unwrap().senders += 1;
        Self {
            shared: self.shared.clone(),
        }
    }
}
impl<T> Clone for SyncSender<T> {
    fn clone(&self) -> Self {
        self.shared.state.lock().unwrap().senders += 1;
        Self {
            shared: self.shared.clone(),
        }
    }
}
impl<T> Drop for Sender<T> {
    fn drop(&mut self) {
        disconnect_sender(&self.shared);
    }
}
impl<T> Drop for SyncSender<T> {
    fn drop(&mut self) {
        disconnect_sender(&self.shared);
    }
}

impl<T> Receiver<T> {
    fn pop(&self, state: &mut State<T>) -> Option<T> {
        let message = state.queue.pop_front()?;
        message.received.store(true, Ordering::Release);
        self.shared.space.notify_all();
        Some(message.value)
    }
    pub fn recv(&self) -> Result<T, RecvError> {
        let mut state = self.shared.state.lock().unwrap();
        loop {
            if let Some(value) = self.pop(&mut state) {
                return Ok(value);
            }
            if state.senders == 0 {
                return Err(RecvError);
            }
            state.receiver_waiting = true;
            state = self.shared.available.wait(state).unwrap();
            state.receiver_waiting = false;
        }
    }
    pub fn try_recv(&self) -> Result<T, TryRecvError> {
        let mut state = self.shared.state.lock().unwrap();
        if let Some(value) = self.pop(&mut state) {
            return Ok(value);
        }
        Err(if state.senders == 0 {
            TryRecvError::Disconnected
        } else {
            TryRecvError::Empty
        })
    }
    pub fn recv_timeout(&self, timeout: Duration) -> Result<T, RecvTimeoutError> {
        let started = Instant::now();
        let mut state = self.shared.state.lock().unwrap();
        loop {
            if let Some(value) = self.pop(&mut state) {
                return Ok(value);
            }
            if state.senders == 0 {
                return Err(RecvTimeoutError::Disconnected);
            }
            let remaining = timeout
                .checked_sub(started.elapsed())
                .unwrap_or(Duration::ZERO);
            if remaining.is_zero() {
                return Err(RecvTimeoutError::Timeout);
            }
            state.receiver_waiting = true;
            let (next, result) = self
                .shared
                .available
                .wait_timeout(state, remaining)
                .unwrap();
            state = next;
            state.receiver_waiting = false;
            if result.timed_out() && state.queue.is_empty() {
                return Err(if state.senders == 0 {
                    RecvTimeoutError::Disconnected
                } else {
                    RecvTimeoutError::Timeout
                });
            }
        }
    }
}
impl<T> Drop for Receiver<T> {
    fn drop(&mut self) {
        let mut state = self.shared.state.lock().unwrap();
        state.receiver = false;
        // Rendezvous senders still own their pending values and recover them.
        // Drop buffered values after unlocking: T::drop may access this channel.
        let buffered = if state.bound != Some(0) {
            core::mem::take(&mut state.queue)
        } else {
            VecDeque::new()
        };
        drop(state);
        self.shared.space.notify_all();
        drop(buffered);
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct SendError<T>(pub T);
impl<T> fmt::Debug for SendError<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("SendError { .. }")
    }
}
impl<T> fmt::Display for SendError<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("sending on a closed channel")
    }
}
impl<T> core::error::Error for SendError<T> {}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum TrySendError<T> {
    Full(T),
    Disconnected(T),
}
impl<T> fmt::Debug for TrySendError<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Full(_) => f.write_str("Full(..)"),
            Self::Disconnected(_) => f.write_str("Disconnected(..)"),
        }
    }
}
impl<T> fmt::Display for TrySendError<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Full(_) => f.write_str("sending on a full channel"),
            Self::Disconnected(_) => f.write_str("sending on a closed channel"),
        }
    }
}
impl<T> core::error::Error for TrySendError<T> {}
impl<T> From<SendError<T>> for TrySendError<T> {
    fn from(error: SendError<T>) -> Self {
        Self::Disconnected(error.0)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RecvError;
impl fmt::Display for RecvError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("receiving on a closed channel")
    }
}
impl core::error::Error for RecvError {}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TryRecvError {
    Empty,
    Disconnected,
}
impl fmt::Display for TryRecvError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Empty => "receiving on an empty channel",
            Self::Disconnected => "receiving on a closed channel",
        })
    }
}
impl core::error::Error for TryRecvError {}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RecvTimeoutError {
    Timeout,
    Disconnected,
}
impl fmt::Display for RecvTimeoutError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Timeout => "timed out waiting on channel",
            Self::Disconnected => "receiving on a closed channel",
        })
    }
}
impl core::error::Error for RecvTimeoutError {}
