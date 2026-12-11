# I/O correctness follow-up, 2026-11-06

This continues [thread runtime](thread-runtime-2026-11-06.md). Correctness and
executable behavior remain the priority; performance tuning is deferred.

## Custom errors retain ownership and context

The bundled io::Error::new accepted any type, discarded its argument and
reported only the error kind's generic message. Error::other inherited that
behavior. Payloads were destroyed immediately; get_ref, get_mut and into_inner
always returned None. Programs lost their error messages, concrete types and
source chains.

Error now distinguishes OS codes, simple kinds, static messages and owned
custom errors. Custom constructors require the same conversion to a boxed
Send + Sync error as rustc. Borrowed/mutable access, ownership extraction and
consuming downcasts preserve the payload. A failed downcast returns the error
with its kind and payload intact. Error::source delegates to the payload's
source, including nested I/O errors; it does not invent another source-chain
level. Display and Debug expose the retained context.

The regression covers payload mutation, failed/successful downcasts, boxed
pointer identity, extraction, thread transfer, nested errors, borrowed/owned
strings and destruction exactly once. NulError and TryReserveError conversions
keep their standard simple/static error behavior. Invalid non-error and
non-Send payloads are rejected before an object file is published.

The saved compiler prints `invalid data`, reports no payload and destroys the
payload at construction. Rustc and the fixed compiler print `visible detail`,
retain the payload and destroy it when its owner drops.

## Platform error classification and formatting

Hard-coded errno values recognized only a few errors. Unrecognized errors
became Other; Display discarded the OS code and platform message. The platform
adapter now classifies errno using system header constants, passing fixed
private IDs rather than assuming errno numbers or Rust enum layouts match.
The implemented ErrorKind variants cover the Unix classifier's results.

Formatting preserves the raw code and uses a per-call strerror_r buffer,
including unknown-code messages and lossy UTF-8 conversion. No shared mutable
message buffer is returned to Rust. Differential tests compare kind, Display
and Debug for 163 codes, including negative/unknown codes, in both editions
and optimization levels. On this macOS host, code 35 now reports WouldBlock
rather than Other.

## Interrupted and partial I/O

Read::read_exact and Write::write_all now retry Interrupted errors while
preserving progress and returning other errors with their original payloads.
Empty buffers remain immediate successes. Short reads and zero writes return
their standard error kinds and static messages.

Read::read_to_string now appends valid partial text even when reading later
fails. Invalid UTF-8 preserves the original String; a read failure takes
precedence over an encoding failure. On successful reads with invalid UTF-8,
the standard InvalidData message is returned.

Write::write_fmt preserves errors from the underlying writer. If a formatter
returns fmt::Error without an I/O failure, it panics as rustc does instead of
fabricating an I/O error. This behavior is compared in explicit abort mode;
unwinding support remains open.

## Validation and limits

- The complete offline compiler workspace/all-targets suite passes all 153 test
  functions, including 108 native fixtures at O0/O2 (216 executions), 54 compile
  regressions, 39 compiler unit tests and 12 ABI tests.
- The two new fixtures are separately compared with rustc in editions
  2021/2024 at O0/O2, including OS output, formatter panic behavior and two
  invalid-payload rejection cases.
- All 19 Igel integration tests pass. The new dependency test checks typed
  payloads across helper/application crates, cold/cached builds and helper
  source edits, with batching enabled/disabled in debug/release profiles.
- A clean native workspace build completes 220 units without cache hits.
  Four native CLI/compiler error probes agree exactly with the host-built
  tool on status, stdout and stderr: missing source, directory source,
  missing manifest and malformed TOML.
- The release host builds and passes all eleven smoke gates. The native-built
  tool passes seven of eleven; std-based check/build/run/test gates still
  reach their 30-second deadlines. This does not establish compiler self-hosting.
- Strict C syntax/warning checks, formatting for the standalone changed Rust
  files and diff whitespace checks pass. The root bundled std source retains
  its existing formatting.

This does not complete I/O or standard-library conformance. Wider platform
execution, panic unwinding, borrow checking, native upstream std and the
remaining compatibility stubs still need validation. No speed gain or unchanged
performance is claimed.

## Local evidence

At the Igel root, `.igel/io-correctness-2026-11-06/` contains:

- `before-after.json`: saved compiler, rustc and fixed compiler behavior;
- `io-comparison.log`: differential execution and rejection checks;
- `complete-compiler-tests.log`, `complete-igel-tests.log`, `release-build.log`;
- `native-build.log`, `native-io/`, `native-cli-errors.json`;
- `host-smoke.json`, `native-smoke.json`;
- `urc-after`, `std-after/`, `binary-hashes.json`: final artifacts.
