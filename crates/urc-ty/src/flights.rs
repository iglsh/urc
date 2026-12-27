//! Who computes what, so that threads that need each other's results don't wait forever.

use std::sync::{Condvar, Mutex};
use std::thread::ThreadId;
use urc_hir::BodyId;
use urc_span::FxHashMap;

#[derive(Default)]
pub(crate) struct Flights {
    state: Mutex<State>,
    landed: Condvar,
}

#[derive(Default)]
struct State {
    /// The thread that checks a body.
    of: FxHashMap<BodyId, ThreadId>,
    /// The body whose results a thread waits for.
    waiting: FxHashMap<ThreadId, BodyId>,
}

/// Lets those that wait for a body go on when dropped.
pub(crate) struct Flight<'a> {
    flights: &'a Flights,
    /// If it's this thread that computes the results.
    body: Option<BodyId>,
}

impl Flights {
    /// Takes on `body`, or waits for the thread that did. `None` if that one waits, over
    /// others maybe, for what this thread is computing.
    pub(crate) fn enter(&self, body: BodyId, is_done: impl Fn() -> bool) -> Option<Flight<'_>> {
        let me = std::thread::current().id();
        let mut state = self.state.lock().unwrap();
        loop {
            let done = is_done();
            let Some(&owner) = state.of.get(&body).filter(|_| !done) else {
                if !done {
                    state.of.insert(body, me);
                }
                let body = (!done).then_some(body);
                let flights = self;
                return Some(Flight { flights, body });
            };
            let mut other = Some(owner);
            while let Some(thread) = other {
                if thread == me {
                    return None;
                }
                let waits_for = state.waiting.get(&thread);
                other = waits_for.and_then(|body| state.of.get(body)).copied();
            }
            state.waiting.insert(me, body);
            state = self.landed.wait(state).unwrap();
            state.waiting.remove(&me);
        }
    }
}

impl Drop for Flight<'_> {
    fn drop(&mut self) {
        if let Some(body) = self.body {
            self.flights.state.lock().unwrap().of.remove(&body);
            self.flights.landed.notify_all();
        }
    }
}
