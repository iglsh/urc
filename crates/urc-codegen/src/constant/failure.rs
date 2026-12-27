//! Why a constant can't be computed, if that's the program's fault.

use std::cell::RefCell;
use urc_span::Span;

/// Where evaluation stopped, and what's wrong there.
type Failure = (Span, String);

thread_local! {
    /// The first one of the constant that's computed on this thread.
    static FAILURE: RefCell<Option<Failure>> = const { RefCell::new(None) };
}

/// A constant that a function needs.
pub(crate) struct Failed {
    pub(crate) span: Span,
    pub(crate) message: String,
    pub(crate) of: String,
}

pub(crate) fn is(span: Span, message: String) {
    FAILURE.with_borrow_mut(|failure| {
        failure.get_or_insert((span, message));
    });
}

pub(crate) fn get() -> Option<Failure> {
    FAILURE.with_borrow(|failure| failure.clone())
}

pub(crate) fn take() -> Option<Failure> {
    FAILURE.take()
}

pub(crate) fn forget() {
    FAILURE.set(None);
}
