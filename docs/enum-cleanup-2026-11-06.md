# Partial enum cleanup, 2026-11-06

This continues [I/O correctness](io-correctness-2026-11-06.md). Correctness and
stable executable behavior remain the priority; performance tuning is deferred.

## Failure

Moving one owned field out of an enum disabled cleanup for the entire enum.
An unmoved sibling's destructor never ran. The minimized example constructs
Pair(Guard(1), Guard(2)), moves and drops the first guard, then exits the enum's
scope. Rustc destroys both guards; the saved compiler destroys only the first
and fails the destructor-count assertion.

The drop elaborator already tracked separate fields for ordinary structs and
tuples, but enums kept a single ownership flag. Clearing that flag for a
projected move also abandoned every remaining payload field.

## Change

Enums without their own Drop implementation now receive separate payload-field
flags when their MIR contains projected moves. Cleanup guards each field with
the enclosing active variant. Guards run from outer to inner, so nested
payloads are not accessed through an inactive enclosing variant. Discriminant
checks use the declared representation and mask signed values appropriately.
Enums with an explicit Drop implementation retain their existing full cleanup;
valid Rust cannot partially move their owned fields.

Each guarded flag is cleared before checking the variant, even when that
variant is inactive. This matters for repeated scope cleanup: a later cleanup
must not revisit a discriminator inside boxed storage that was already freed.
Box allocations remain owned separately when their contents are partially
moved. Moving one field leaves its siblings initialized; assigning a new whole
value cleans up the old remaining fields and initializes the new flags.

Enums without projected moves keep their existing cleanup path. Ordinary
unguarded cleanup keeps its previous control-flow shape. This is a correctness
change; neither a speed gain nor unchanged compilation performance is claimed.

## Regression scope

`enum_partial_cleanup.rs` checks destructor counts and duplicate destruction,
drop order, conditional moves, inactive variants, nested Option values,
negative signed discriminants, generic owned parameters, failed guards, early
returns, boxed enum payloads, whole-value reassignment, temporary scrutinees,
ordinary custom Drop behavior and repeated loop cleanup. It also covers owned
enums captured by direct and boxed FnOnce closures.

The standalone comparison agrees with rustc in editions 2021/2024 at O0/O2.
The fixture also runs in the native execution corpus and the Apple architecture
link checks. These tests do not establish general move/borrow checking or
complete array/slice move-path handling.

## Validation

The complete offline compiler workspace/all-targets suite passes all 154 test
functions, including 109 native fixtures at O0/O2 (218 executions), 54 compile
regressions, 39 compiler unit tests and 12 ABI tests. The release host builds
and passes all eleven smoke gates. The native-built tool passes seven of
eleven; its std-based project check/build/run/test gates still exceed the
30-second deadlines. Formatting and diff whitespace checks pass.

The native workspace rebuild completes all 220 units without cache hits. The
rebuilt native compiler passes all 24 existing no-core compilation/execution
checks. All 19 Igel integration tests pass. The unresolved std-based native
project gate remains separate from these successful subset checks.

## Evidence

At the Igel root, `.igel/enum-cleanup-2026-11-06/` contains:

- `probe.rs`, `before.json`: minimized failure under rustc and the saved compiler;
- `comparison-final.log`: both editions and optimization levels;
- `complete-compiler-tests.log`, `complete-igel-tests.log`, `release-build.log`;
- `native-build.log`, `native-enum/`, `native-corpus.json`;
- `host-smoke.json`, `native-smoke.json`;
- `urc-after`, `std-after/`, `binary-hashes.json`: final snapshots.
