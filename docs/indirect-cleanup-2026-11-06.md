# Indirect assignment cleanup, 2026-11-06

This continues [partial enum cleanup](enum-cleanup-2026-11-06.md).
Correctness and stable executable behavior remain the priority; performance
tuning is deferred.

## Failure

Ordinary assignment through a mutable reference or raw pointer overwrote an
initialized value without running its destructor. A minimized generic
replacement function loses the first Guard's cleanup: rustc destroys both
the replaced guard and its replacement, while the saved compiler destroys
only the replacement. This can leak memory and skip application cleanup.

The drop elaborator excluded every assignment destination containing a
dereference from its ownership tracking. That also skipped restoring ownership
after moving a pointee out of a Box and assigning a new value into its slot.
The new pointee could consequently escape scope cleanup.

## Change

The elaborator distinguishes owned Box projections from borrowed destinations.
Owned projections use their existing initialized flags, including separate
pointee and allocation flags after Box moves. Assignment cleans up the old
initialized parts and marks the replacement initialized. A shallow allocation
flag cannot stand in for an initialized pointee.

Assignment through a reference or raw pointer drops the destination's old
value independently of local flags: initialized storage is required by that
operation. The pass also handles these assignments in functions with no owned
local requiring a flag. Right-hand-side evaluation precedes destruction, and
destruction occurs at the original address, as checked with a pinned value.

Initialization through ptr::write and MaybeUninit::write remains distinct from
ordinary assignment and does not drop the previous storage. This change does
not add borrow checking, unwind cleanup or complete move-path analysis.

Generated CoroutinePoll/CoroutineDrop instances explicitly retain their own
frame initialization and cleanup state machine. Their projected assignments
can initialize moved or uninitialized frame slots through Pin/raw pointers;
applying ordinary replacement drops to those writes caused duplicate async
destruction in the first full-suite run. The codegen boundary now identifies
those instances directly rather than relying on the local types to reveal
them. General coroutine assignment conformance remains a separate audit.

## Regression scope

`indirect_assignment_cleanup.rs` checks generic mutable-reference replacement,
right-hand sides reading the old value, constant Drop values, ordinary Box
replacement, repeated move/reinitialization, boxed tuple and enum fields,
nested boxes, raw pointers, ptr::read/write, MaybeUninit, mem::replace/swap,
ManuallyDrop, array elements, mixed moved/borrowed enum bindings, FnMut and
FnOnce captures, and Pin::set on a non-Unpin value. Drop counters reject
duplicate destruction and verify cleanup order; owned strings exercise actual
allocation cleanup.

The dedicated comparison includes both the new fixture and `async_state.rs`,
covering completion, cancellation and partial moves across suspension. It
agrees with rustc in editions 2021/2024 at O0/O2.
The fixture also participates in the native execution corpus and Apple
architecture ABI/link checks.

## Validation

The rebuilt release host passes all eleven smoke gates, and all 19 Igel
integration tests pass. The native workspace rebuild completes all 220 units
without cache hits. The resulting native compiler passes all 24 no-core
compilation/execution checks. Its release smoke result remains seven of eleven:
the std-based project check/build/run/test commands each exceed 30 seconds.
The existing compiler-host release blocker remains open.

The complete offline compiler workspace/all-targets rerun passes all 155 test
functions, including 110 native fixtures at O0/O2 (220 executions), 54 compile
regressions, 39 compiler unit tests and all 12 ABI tests. The final rerun
finished on 2026-11-07. Changed Rust files pass rustfmt checks, and diff
whitespace checks pass. The workspace-wide formatting
check still reports unrelated differences in `urc-syntax/src/parser/expr.rs`
and `tests/channels.rs`, which this fix does not edit. No compilation speed
gain or unchanged performance is claimed.

## Evidence

- `probe.rs`, `before.json`: minimized failure with rustc and the saved compiler;
- `box-probe.rs`, `box-comparison.json`: independent moved-out Box failure
  before the fix and agreement with rustc after it;
- `comparison-final.log`: both compilers, fixtures, editions and optimization levels;
- `complete-compiler-tests-final.log`, `complete-igel-tests-final.log`, `release-rebuild.log`;
- `native-build-final.log`, `native-indirect/`, `native-corpus.json`;
- `host-smoke.json`, `native-smoke.json`;
- `urc-after`, `std-after/`, `binary-hashes.json`: final snapshots.
