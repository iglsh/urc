# Live crate progress and native runtime, 2026-11-04

Build and check now show actual crate names and phases during shared compilation.
The generated root tools pass help/version checks, and the generated `hyprlnk`
can link a C program through `cc`; that program runs and prints `native linker ok`.
Generated Igel's own build operation still encounters runtime blockers. These
results do **not** establish full native self-hosting or full Rust compatibility.

## Progress

The shared frontend reports producer-specific resolving, checked, building and
compiled events. The compiler invoker consumes these while the child is running.
Build and check use the same event path and redraw at up to 30 Hz, showing the
latest active crate. There are no artificial delays or fabricated completions.

Library/check completions advance the visible count provisionally. Executables
advance after successful emission/linking. Final pipeline events reconcile the
counts without counting a crate twice. Cache entries are committed only after
the whole batch succeeds, regardless of the displayed progress.

Real terminal captures, including increasing counts and crate names, are in
`.igel/root-build-performance/progress-build.tty`, `progress-check.tty` and
`progress-runtime-final.tty`. The latest build capture reaches 220/220. A terminal
recorder's wall time includes its own shutdown overhead; direct command timing
is the appropriate end-to-end measurement.

## Executable correctness

- Native startup supplies `argc`/`argv` to bundled std. Argument iteration is
  double ended and converts Unicode lazily, preserving raw OS argument bytes.
  Panics print their message before aborting.
- Immutable frozen constant borrows live in the constant pool, including generic
  function tables. This fixes dangling clap styles and anyhow error tables.
  Runtime expressions, mutable borrows and interior-mutable values retain their
  temporary storage. Promotion is deliberately conservative.
- Type-relative forwarding uses declared trait bounds before unrelated blanket
  impls. Separate instantiations of the same trait keep their own inferred args.
- Nested closed trait goals validate specialization bounds. Flattening vectors
  no longer incorrectly selects the array-only `TrustedLen` implementation.
- Monomorphic MIR elaborates conditional drops for parameters, locals and
  temporaries, tracking moves, field replacement and scope/loop exits. Box drop
  glue destroys its pointee before freeing the allocation. Hyprlift propagates
  private drop flags through the CFG and removes unnecessary checks in both
  debug and release without removing required destruction.
- Oversized arm64 conditional branches expand into an inverted condition plus a
  long branch. Labels and relocations are rebased together. Large ordinary calls
  retain the earlier local veneer support.
- Mach-O chained-fixup page coverage ends at actual file-backed fixups, preventing
  dyld from mapping file bytes over zero-fill storage. TLS descriptors have the
  required alignment. This fixes the observed mimalloc startup corruption.

## Bundled Unix runtime

File APIs now own real descriptors and perform reads, writes, seeking, metadata,
directory iteration, permissions, links, copying, renaming and removal. Missing
paths and invalid input return real errors. Descriptor conversions transfer
ownership; cloning duplicates the OS descriptor. Modification/access timestamps
are real; unsupported creation-time queries return an error.

Commands create real processes with arguments, environment overrides/removals,
working directories, file redirection and pipes. Executable lookup uses the
child's PATH. Output capture drains stdout and stderr together to avoid pipe
deadlocks. Waiting, polling, exit codes, signals and kill use the OS. Unsupported
pre-exec/uid/gid configuration returns an error instead of silently ignoring it.

Scoped threads execute and join, including nested tasks and forgotten handles.
Executable discovery, platform constants and PATH splitting/joining are real.
Monotonic and wall clocks, sleeps and file timestamps replace the former zero
clock values; timeout waits measure elapsed time.

A small C adapter uses system headers for platform-specific structures and
constants. It is cached by source and target, published atomically, and included
in executables, shared libraries and static archives. This is an OS ABI adapter;
Rust frontend, optimization and machine-code emission remain urc/hyprlift.
Native Unix execution was tested on macOS arm64; this does not validate every
Unix platform, deployment target or std API.

## Validation and limits

Passed: 86 native program fixtures at both O0 and O2; 53 compiler regressions;
11 native ABI tests; 10 Igel native integration tests; 38 scheduler tests;
9 compiler-invoker tests; batch and four sysroot tests. Additional native tests
cover raw arguments, real files/descriptors, process environment and large dual
pipe output, clocks/sleeps/timeouts, and host-observed file timestamps. Hyprlift's
12 tests and three arm64 range/veneer tests passed during this work.

Root builds use the rustc-built `target/debug/igl` with embedded urc and the
normal home cache. It has not been replaced by a native self-build. Direct final
build/check commands, wall times, hashes, cache counts and logs are retained in
`.igel/root-build-performance/runtime-final-validation.json`. Historical latency
comparisons in [the earlier report](root-workspace-performance-2026-11-04.md)
describe that earlier compiler snapshot, before these runtime changes.

The final native root Igel reaches planning for a one-package project, then
returns an invocation I/O error: Igel's child-priority setup requires an
unsupported pre-exec hook. An earlier version that ignored that hook instead
failed in worker heap cleanup. With mimalloc it hung in thread teardown; a
diagnostic build using the system allocator aborted on an invalid free. Changing
allocators therefore does not solve that compiler defect. The diagnostic source
copy was removed; production allocator selection remains unchanged. Captures are
`native-selfhost-process.json`, `native-selfhost-system.json` and
`lldb-native-system-allocator.log` in the same local results directory.

Drop elaboration is incomplete for some coroutine/partial-move/lifetime cases.
Full borrow checking, std coverage, native Igel self-hosting and millisecond
compilation of arbitrary crates remain unfinished. Cold root builds still take
tens of seconds. Startup and linking success must not be reported as proof of
Rust's complete safety guarantees or full executable correctness.
