# Ownership stability follow-up, 2026-11-06

This continues [runtime correctness](runtime-correctness-2026-11-06.md).
Correct execution remains the priority; no performance tuning or speed claim
is part of this change.

## Consuming closure captures

The native compiler's null drop receiver was an ownership failure. Its AST
resolver moved into a closure through `if let Some(resolver) = resolver`, but
capture analysis classified every pattern scrutinee as a shared borrow. The
closure destroyed the resolver; the original Option still owned the same bytes
and destroyed them again. A reduced Option/Vec/Box program printed its payload's
destructor twice and crashed with the saved compiler.

Capture analysis now examines the checked binding modes and binding types.
Moving a non-Copy pattern binding consumes the capture; `ref`, match ergonomics,
Copy bindings and wildcards preserve borrowing, and mutable reference bindings
request mutable captures. This applies to match, conditional let and ordinary
let patterns, recursively through destructuring and alternatives.

A second failure appeared after removing that crash. The native compiler
finished generating an executable but spun inside mimalloc's process-exit
collection. Allocator assertions exposed double frees while destroying the
command's boxed Options. Capture analysis also treated every explicit dereference
as a borrow, including `|| compile(*options, dev)`. Moving a non-Copy pointee out
of Box now consumes the capture. Borrowed and Copy pointee reads retain borrowing
captures and can still implement Fn. Existing move/drop elaboration then tracks
the Box allocation separately from its moved contents.

`closure_pattern_ownership.rs` covers both failures, nested consumers, guards,
struct/tuple/array/or patterns, repeated borrowed/Copy reads, mutable bindings,
boxed moves and owned destructor counts. Both Rust editions and O0/O2 agree with
rustc.

## Guarded pattern ownership

A larger native-host probe exposed a third double free. The associated-type
normalizer matches a projected type twice: the first arm has a guard and the
second handles the guard's false case. MIR moved the owned Vec binding before
evaluating the guard. A false guard left an initialized binding to destroy and
allowed the next arm to move the same allocation again. The production allocator
sometimes crashed later during an unrelated allocation; debug mimalloc reported
the invalid free directly in Normalizer::fold_ty. This failure occurred while
compiling the specialization fixture at O2, but was a general match-lowering
bug rather than an optimization specific to that fixture.

Guards now see value bindings as aliases of the tested scrutinee places. The
builder restores the arm's variable mappings after lowering the guard, then
initializes owned bindings only on its success edge. A false guard transfers no
ownership. Reference bindings continue to produce references.

`match_guard_ownership.rs` checks failed and successful guards, guard reads,
wildcard fallback with delayed destruction, or-patterns, mutable references,
match ergonomics and vectors moved by a later arm. The saved compiler aborts
on incorrect destructor counts. Rustc and the fixed compiler agree at O0/O2
in editions 2021 and 2024.

## Release gates and scope

The release smoke script now checks a small compiler invocation separately from
bundled std loading, then executes and checks its generated program. Compiler
success requires normal completion; an executable left behind before a crash or
hang is insufficient. Allocator error diagnostics also fail the gate even if a
debug allocator returns status zero. The script has eleven gates.

After all three fixes, native-built Igel compiles and executes all twelve
no-core fixtures at O0/O2 (24 checks), checking normal compiler completion and
exact program output. Twelve repeated specialization O2 checks pass with the
normal allocator and twelve with mimalloc assertions, without allocator error
diagnostics. The original basic-program compiler probe completes normally.

The complete offline compiler workspace/all-targets suite passes all 150 test
functions, including 105 native fixtures at O0/O2 (210 executions), 54 compile
regressions, 39 compiler unit tests and 12 ABI tests. Both new fixtures also
pass the separate rustc comparison in editions 2021/2024 at O0/O2 (16 total
compiler/program pairs). All 18 Igel integration tests pass. The release host
builds successfully and passes all eleven smoke gates. Formatting, Python
syntax and diff whitespace checks pass.
The final native smoke run passes seven of eleven gates. Version, help,
project discovery, metadata, tree and the two new compiler checks pass. The
std-based two-package check/build/run/test gates each reach their 30-second
deadline. This is an unresolved compiler-host completion gate, not evidence of
a deadlock or a completed project build. Earlier 180-second diagnostics remain
historical evidence, not new timing claims. Builds and tests overlapped; none
of these durations is a controlled benchmark.

Broad rustc parity remains open, including borrow checking, unwinding, native
upstream std and the ecosystem/platform matrix. No selected test establishes
release readiness.

## Reproductions and local evidence

Evidence is under `.igel/runtime-correctness-2026-11-06/` at the Igel root:

- `pattern-minimal-before.json`, `box-capture-minimal-before.json`,
  `guard-ownership-before.json`: saved compiler failures;
- `guard-and-capture-comparison.json`: both new fixtures compared with rustc;
- `drop-type-trace.log`, `native-drop-traced-crash.log`: AST ownership diagnosis;
- `native-pattern-basic-sample.txt`: allocator exit hang after the first fix;
- `native-pattern-first-invalid-free-frames.log`: boxed Options double free;
- `native-specialization-repeats.json`,
  `native-specialization-first-invalid-free.log`: guarded Vec double free;
- `native-ownership-final/`, `native-ownership-allocator-final/`: final native
  builds, with and without mimalloc assertions;
- `ownership-final-native-corpus.json`,
  `ownership-final-specialization-repeats.json`: final native compiler probes;
- `ownership-final-compiler-tests.log`, `ownership-final-igel-tests.log`,
  `ownership-final-release-build.log`: complete regression/build evidence;
- `ownership-final-host-smoke.json`, `ownership-final-native-smoke.json`:
  separate smoke-gate results for host-built and native-built tools;
- `urc-ownership-final`, `std-ownership-final/`,
  `ownership-final-binary-hashes.json`: final source-loaded library and binary
  snapshots.

Temporary type tracing and the allocator abort callback were removed from source.
The intermediate diagnostic binaries remain separate from final artifacts.
