# Thread runtime follow-up, 2026-11-06

This continues [ownership stability](ownership-stability-2026-11-06.md).
Correctness remains the priority. There is no performance tuning or controlled
speed comparison in this follow-up.

## Parking and notification tokens

The bundled runtime implemented park and park_timeout as yield_now and unpark
as an empty function. It had no persistent notification token or the
release/acquire synchronization associated with consuming that token.

Unix Thread handles now share a reference-counted platform state containing a
mutex, condition variable and one notification token. Unpark records the token,
even before the target starts waiting; repeated notifications coalesce. Park
atomically checks/consumes it or waits. Timed waits use monotonic deadlines,
handle zero timeouts, and saturate overflowing deadlines for very large Rust
Durations. Predicate checks and condition waits share the mutex, so a notifier
cannot slip between checking the token and entering the wait.

State belongs to handles rather than recyclable OS thread IDs. A handle can be
cloned, sent to another thread, retained after join and safely unparked after
its target exits. Pthread TLS owns a reference until teardown completes. Its
destructor preserves the state through destructor passes so ordinary Rust TLS
destructors can still call current, name, unpark and park. Normal main return
releases that reference after Rust TLS cleanup.

## Names and scoped builder options

Requested names were discarded, including by Thread::name. Thread handles now
retain immutable UTF-8 name storage. JoinHandle::thread, cloned handles and
current agree, including during Rust TLS destruction and after join. Empty and
long Unicode names remain intact in the Rust API; unnamed workers return None.
The native Rust startup wrapper initializes the main name to "main". Interior
null bytes cause a panic when spawning, as under rustc. OS-visible debugger
names are not implemented by this change.

Builder::spawn_scoped previously discarded its builder by calling scope.spawn.
It now uses the same configured spawning path as ordinary Builder::spawn,
retaining names and stack sizes and returning OS setup errors. Scope::spawn
keeps its normal infallible interface. Scoped task registration and joining
remain shared, including when a scoped handle is forgotten.

The saved compiler reports None for main, parent-handle and child names, and
accepts a scoped stack size of usize::MAX. Rustc and the fixed compiler report
the requested names and reject that impossible stack size.

## Regression coverage

`thread_parking.rs` checks pending-token consumption, zero and very large
timeouts, notification coalescing, repeated notification/wait races, delayed
wakeups, handle survival after join, names during TLS destruction, unnamed/empty/
Unicode names, scoped names, a large scoped stack used by recursive code and
scoped stack setup errors. Timeout checks allow
spurious returns and retry controlled waits rather than assuming each park
must sleep for the whole requested interval.

`thread_runtime.rs` compares this program with rustc in editions 2021/2024 at
O0/O2, then separately checks rejection of null-byte names in abort mode. All
children have deadlines to detect lost notifications. The fixture also runs in
the ordinary native corpus and both Apple architecture link checks.

The full offline workspace/all-targets suite passes all 151 test functions,
including 106 native fixtures at O0/O2 (212 executions), 12 ABI tests and the new
thread comparison. All 18 Igel integration tests pass. The release host builds
and passes all eleven smoke gates. The rebuilt native tool passes all 24
no-core compiler/executable checks and seven of eleven smoke gates; its
std-based project check/build/run/test gates still exceed their deadlines.
Strict C syntax/warning checks, formatting for the changed standalone Rust
files and diff whitespace checks pass. The bundled root std source retains its
existing formatting.

## Compiler-host investigation remains open

A persistent two-package native Igel check was sampled along with its compiler
child. The parent waited for compiler output; the compiler actively collected
and resolved std source. A separate one-worker metadata probe with a frozen
stdlib snapshot reached collect/load at about 101 seconds, then exceeded a
300-second diagnostic deadline while resolving. A later sample taken after
collection shows a worker executing glob-import propagation and linear map
lookups, rather than waiting on a lock. This does not prove eventual completion
or exclude a logical resolution loop. The bundled map implementation uses
linear searches; performance work remains deferred rather than substituting a
speed change for completion of the correctness gates.

Broad rustc parity remains open: native std-based project completion, borrow
checking, unwind recovery, remaining std APIs and the platform matrix still
need their own evidence. Foreign-thread teardown combinations and names as
seen by OS debuggers remain outside the verified thread subset.

## Local evidence

Evidence is under `.igel/compiler-host-followup-2026-11-06/` at the Igel root:

- `native-check-sample.txt`, `native-compiler-sample.txt`, `native-check.log`;
- `native-std-long.json`, `native-std-long.log`, `std-before/`;
- `native-std-late.json`, `native-std-late-sample.txt`: post-collection sample;
- `thread-comparison-before-after.json`: rustc, saved compiler and fixed compiler;
- `parking-comparison-with-scoped-stack.log`: differential executable checks;
- `complete-compiler-tests.log`, `complete-igel-tests.log`,
  `complete-release-build.log`: final validation;
- `native-thread-runtime/`, `native-corpus.json`: rebuilt native workspace tool
  and 24 no-core compiler checks;
- `host-smoke.json`, `native-smoke.json`: separate host/native release gates;
- `urc-after`, `std-after/`, `binary-hashes.json`: final frozen artifacts.
