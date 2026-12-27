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

/// What's said to the user about errors that are the program's fault for sure. Others may be
/// about what isn't supported.
pub(crate) fn meaning(error: &str) -> Option<&'static str> {
    const KNOWN: [(&str, &str); 14] = [
        (
            "constant dereference outside allocation",
            "memory access failed: the pointer is at or beyond the end of the allocation",
        ),
        (
            "constant dereference without a symbolic pointer",
            "memory access failed: the pointer has no provenance",
        ),
        (
            "constant pointer offset outside allocation",
            "in-bounds pointer arithmetic failed: the result is outside of the allocation",
        ),
        (
            "constant pointer has no provenance",
            "in-bounds pointer arithmetic failed: the pointer has no provenance",
        ),
        (
            "constant unchecked arithmetic overflow",
            "arithmetic overflow in unchecked operation",
        ),
        (
            "constant evaluation violated an intrinsic assumption",
            "`assume` called with `false`",
        ),
        (
            "constant execution reached unreachable code",
            "entering unreachable code",
        ),
        (
            "constant slice size overflow",
            "slice is bigger than largest supported object",
        ),
        (
            "constant evaluation recursion limit",
            "reached the configured maximum number of stack frames",
        ),
        (
            "cyclic constant static read",
            "encountered static that tried to access itself during initialization",
        ),
        (
            "constant requires an inhabited type",
            "evaluation panicked: aborted execution: attempted to instantiate an uninhabited type",
        ),
        (
            "constant requires a zero-valid type",
            "evaluation panicked: aborted execution: attempted to zero-initialize a type that \
             doesn't permit it",
        ),
        (
            "misaligned constant byte write",
            "accessing memory based on a pointer that isn't aligned",
        ),
        (
            "disjoint_bitor operands overlap during constant evaluation",
            "`assume` called with `false`",
        ),
    ];
    let known = KNOWN.iter().find(|(own, _)| error.ends_with(own))?;
    Some(known.1)
}
