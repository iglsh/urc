# Runtime correctness follow-up, 2026-11-06

This continues [release readiness](release-readiness-2026-11-06.md).
The later [ownership follow-up](ownership-stability-2026-11-06.md) fixes the
compiler drop crash recorded below and reports the newer validation scope.
The current priority is Rust correctness and stable executable behavior;
performance tuning is deferred. No speed gain or unchanged performance is
claimed by these tests.

## Thread-local ownership and Rust thread identities

The bundled `LocalKey` stored values forever in a global vector indexed by
`pthread_t`. It never called their destructors. When the OS reused a thread
identifier, a new thread could read the previous thread's value, including
values whose types were not `Send`.

Each thread now owns a pthread-backed registry. Values have stable boxed
addresses; the registry retains no borrow across initializers or user callbacks.
Thread exit destroys initialized Drop values, rejects access to a key during
its destruction, and handles further keys initialized by destructors. No-Drop
values remain available until user destructors finish, then their storage is
freed. This also supports nested initialization and reentrant access to live
keys without a global lock held across user code.

`Cell::set` and `RefCell::set` initialize a key from the supplied value without
running its declared initializer, matching rustc. RefCell `take` and `replace`
are also available.

Rust thread IDs now use unique logical identifiers rather than recycled OS
handles. A spawned thread and its `JoinHandle::thread()` agree on the ID.
The ID remains stable during TLS destruction; Darwin's cleanup order requires
preserving it through pthread destructor passes. OS handles remain separate
for joining and `as_pthread_t`.

The saved compiler fails three minimized reproductions: a destructor count
stays zero, a new thread reads 42 instead of its initializer's zero, and a Rust
thread ID repeats. Rustc and the updated compiler pass. The permanent lifecycle
program additionally checks non-Send Rc/RefCell values, destructors accessing
other keys, keys initialized during destruction, repeated and concurrent
threads, and initializers that must be skipped by setters.

## Requested thread stacks

`Builder::stack_size` previously discarded the requested size. Thread creation
now applies pthread attributes, clamps small requests to the platform minimum,
rounds to page size, and returns setup errors instead of silently ignoring
them. The default follows `RUST_MIN_STACK` when valid, otherwise 2 MiB; explicit
builder sizes take precedence. The thread-create wrapper keeps platform types
and constants inside C headers.

A recursive stack-use program succeeds with an 8 MiB request under rustc and
urc at O0/O2. The saved compiler crashes on it. Small requests and an
impossible request are checked as well. Thread names and full park/unpark
semantics remain unfinished.

## Main return values and cleanup

The C entry previously called Rust main as if it returned unit and then always
returned zero. This ignored `ExitCode`, `Result` errors and custom `Termination`
implementations; aggregate main returns also require a different ABI.

The entry now calls a typed Rust startup wrapper. It receives main's actual
return type, calls `Termination::report`, performs main-thread TLS cleanup on
normal return, and returns the reported status to C. The wrapper uses the correct
first-argument register on each supported architecture. Main-thread TLS needs
explicit cleanup because returning from C main does not call `pthread_exit`.

Tests compare unit, error Result, successful Result containing ExitCode, a large
aggregate implementing Termination, and a diverging main against rustc at O0/O2.
They check exact status and output, including report/cleanup order. Native
object generation rejects five invalid main forms without emitting an object.
The aggregate entry also cross-links for both Apple architectures and executes
on the host architecture.

## Conditional temporary lifetimes

A native compiler probe panicked in inference fallback: `matches!` borrowed a
RefCell in an if condition, but urc retained that temporary into the branch
that needed a mutable borrow. The same bug affects ordinary Rust programs.

Boolean conditions and individual lazy-boolean operands now release their
temporaries before entering a branch or evaluating the next operand. The bool
result is saved before dropping the condition's owners. Pattern scrutinees
retain their existing binding lifetime; named owners are not dropped as
temporaries. General lifetime/promotion conformance, including edition-specific
if-let else temporary shortening, remains open.

The regression covers if/else, while, &&, ||, skipped operands, match guards,
named owners and borrowed if-let bindings. It agrees with rustc in the 2021 and
2024 editions at O0/O2. A Copy operand preserves the existing release branch
elimination behavior; the dead-branch assembly regression still passes.

## Validation and remaining compiler blocker

The focused rustc comparisons and all 18 Igel native integration tests pass.
The dependency test checks TLS isolation/destruction and thread identities
across a helper crate, cached builds and a source edit, with batching enabled
and disabled in debug and release profiles. The complete compiler workspace/all-targets suite passes all 150 test
functions, including 103 native programs at O0/O2 (206 executions), 54 compile
regressions, 39 compiler unit tests and 12 ABI tests. The main-entry comparison
adds 20 executions and five invalid-main rejection comparisons. The configured
upstream std metadata probe and the final release host build pass as well.
Formatting, whitespace and strict C syntax/warning checks pass for the changed
standalone files; the bundled root std source retains its existing formatting.

The rebuilt native Igel still cannot reliably act as the compiler host. The
small no-core compiler probe now passes the earlier borrow failure but crashes
in generated drop glue while destroying a vector. The debugger records a null
drop receiver. This is an **open correctness blocker**, not a successful
self-host. Next work should minimize that move/drop/layout failure; do not
hide it with null checks that skip destruction.

The std-based two-package native check also exceeds a 180-second deadline,
including a one-worker diagnostic run. It reports active resolution. This
does not establish a deadlock or successful compilation, and its timing is not
a benchmark: builds, diagnostics and regression suites overlapped. Performance
tuning remains deferred.

Local evidence is under `.igel/runtime-correctness-2026-11-06/` at the Igel root:

- `before-threading.json`, `threading-comparison.json`, `stack-before.json`;
- `before-main.json`, `after-main-initial.json`, `main-tests.log`;
- `condition-comparison.json`, `condition-temps-before.log`;
- `complete-compiler-tests.log`, `complete-igel-tests.log`, release build logs;
- `native-basic-result.json`, `native-basic-fixed.json`,
  `native-basic-backtrace.log`, `native-basic-crash-detail.log`;
- the native binaries, frozen compiler/stdlib snapshots, commands and hashes.

The no-core crash can be reproduced with the generated tool:

```sh
.igel/runtime-correctness-2026-11-06/native-condition/debug/igl __urc \
  --edition=2021 -Coverflow-checks=off urc/tests/run-pass/basic.rs \
  -o /tmp/urc-native-basic
```

Full borrow checking, panic unwinding, native upstream std, custom I/O error
payloads and the wider platform/library support matrix remain open. Passing
the selected regressions does not establish rustc parity.
