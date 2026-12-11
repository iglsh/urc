# Using urc with Igel

`urc` is designed to serve as the high-throughput debug compiler engine for [Igel](https://github.com/runepm/igel).

When developers run `igl build` during development, Igel aims for sub-second turnarounds. Rather than shelling out to `rustc` with LLVM at `-O0` for every intermediate change, Igel delegates debug compilation to `urc`.

This document explains how `urc` is invoked, how flags and dependencies are passed, how sysroot resolution works, and how to troubleshoot compilation issues.

---

## 1. Invocation Model

`urc` accepts a command-line interface that mirrors `rustc`. Igel invokes `urc` using standard compiler arguments:

`igl build --compiler urc` and `igl check --compiler urc` use the compiler
embedded in that Igel executable. Set `URC=/path/to/urc` to select a standalone
compiler explicitly. Old sibling or PATH executables are not selected implicitly.

```bash
urc \
  --edition=2024 \
  --crate-name=my_crate \
  --crate-type=bin \
  --sysroot=/home/user/.rustup/toolchains/1.98.1-x86_64-unknown-linux-gnu \
  -o target/debug/my_crate \
  src/main.rs
```

Compatible target graphs share one frontend for `igl build --compiler urc`,
including release builds. Changed producers are checked once, and native outputs
are staged until all checks and links succeed. Set `IGEL_URC_BATCH=0` to use
per-crate invocations. Host build scripts and procedural macros use the host
compiler. Wrapped/sandboxed jobs, mixed targets, repeated roots and explicit
`no_core` roots use the per-crate path.

### Key Differences from `rustc`:
- **Borrow checking**: `urc` does not yet perform full borrow checking. Use `igl check --compiler rustc` for Rust's borrow and lifetime checks; `igl check --compiler urc` exercises urc's own front end.
- **Backend**: `urc` emits AArch64 and x86-64 instructions directly from MIR. macOS uses Mach-O objects; x86-64 Linux uses ELF. It does not pass Rust code to LLVM or rustc for native generation.
- **Linking**: A C driver supplies the SDK and C runtime. When Igel selects embedded hyprlnk, the driver invokes it with the appropriate linker command line. Source-backed `lib`/`rlib` artifacts retain source metadata; final binaries monomorphize dependency bodies.

---

## 2. Standard Library Discovery (`--sysroot`)

`urc` compiles Rust code from source, including standard library crates like `core` and `alloc`.

When `--sysroot <PATH>` is specified (pointing to a Rust toolchain with `rust-src` installed), `urc` automatically discovers upstream crates:

```bash
# Compile alloc using sysroot core
urc \
  --edition=2024 \
  --crate-name=alloc \
  --crate-type=lib \
  --sysroot ~/.rustup/toolchains/1.98.1-x86_64-unknown-linux-gnu \
  ~/.rustup/toolchains/1.98.1-x86_64-unknown-linux-gnu/lib/rustlib/src/rust/library/alloc/src/lib.rs \
  -o /tmp/liballoc.rlib \
  --urc-time
```

`urc` will automatically inspect `$SYSROOT/lib/rustlib/src/rust/library/core/src/lib.rs` to satisfy dependencies without needing manual metadata extraction.

For **upstream std**, first prepare the checked Rust 1.98.1 source sysroot:

```sh
python3 urc/tools/prepare_upstream_std.py \
  --urc urc/target/debug/urc --output .igel/upstream-std
IGEL_URC_SYSROOT="$PWD/.igel/upstream-std" \
  CARGO_ENCODED_RUSTFLAGS='-Cpanic=abort' \
  target/debug/igl build --manifest-path /path/to/project/Cargo.toml --compiler urc
```

These commands run from the parent Igel checkout with rust-src installed.
`IGEL_URC_SYSROOT` selects target library interfaces while host build scripts
and procedural macros retain rustc's std. Prepared interfaces take precedence
over bundled std; passing an ordinary rustc sysroot retains the bundled fallback.
The prepared interfaces reference installed sources and are not relocatable.
See [supported configuration, executable gates and remaining limitations](upstream-std-2026-11-10.md).

---

## 3. Workspace Integration and Host Compilation

For current validation, see the [2026-11-04 stability report](stability-2026-11-04.md).
The fresh workspace check passes after fixing platform dependency probing,
producer aliases and macro isolation. Native self-hosting remains incomplete.

URC's current `.rmeta` format refers to dependency source files and records active
configuration flags and transitive dependency artifacts. Source and artifact paths
are made absolute when metadata is written, so packages can be compiled from
different working directories. The source tree and referenced artifacts must remain
available; this is not yet a portable, serialized replacement for rustc metadata.

The compiler integration suite covers a three-crate dependency chain built from
separate package directories, crate discovery alongside an unrelated local
`src/lib.rs`, and local macro/value imports whose names match registry packages.
These checks establish dependency-resolution behavior, not full Igel workspace
compilation or native execution support on every host.

For workspace bring-up, build urc and select that exact executable:

```bash
cargo build --manifest-path urc/Cargo.toml --bin urc
URC="$PWD/urc/target/debug/urc" target/debug/igl check \
  --workspace --compiler urc --offline --locked -j 2
```

On 2026-10-28, the workspace check passed with `-j 4`: 177 units compiled and
42 were cached. This covers the workspace's default library and binary targets,
including `igl`, the compiler library, the scheduler, resolver, registry, and
cache crates. Host units still use rustc as described below.

The plain `igl check --compiler urc` command was also verified from the workspace
root using Igel's embedded compiler, without a `URC` override: 162 units compiled,
57 were cached, and the check completed successfully in 576.76 seconds. The exact
`igl build --compiler urc` command at that time reported unsupported
`aarch64-apple-darwin` code generation. Apple native code generation was added
on 2026-10-29; the full Igel self-build still needs the language/runtime work below.

After the 2026-10-29 performance fixes, a forced workspace check completed in
74.37 seconds with all 219 units compiled and none cached. The same `hyper-util`
invocation fell from 218.46 seconds to 5.69 seconds. A writable normal CAS was
also verified: the immediate repeat reused all 219 units and reported 0.08 seconds
of execution. See the parent workspace's `docs/performance.md` for measurement
conditions and the difference between execution time and full command time.

Native-backend follow-up measured a forced 219-unit check at 32.18 seconds;
subsequent revisions have been slower. A controlled 2026-11-01 offline, locked
comparison measured 63.215 seconds for Igel/urc and 21.635 seconds for
Cargo/rustc in fresh output directories. Three alternating cached repetitions
had medians of 0.173 and 0.198 seconds respectively; Igel reused all 219 units.
The normal CAS was writable and no other builds ran during the comparison.
See `.igel/compiler-bench/20261101-000627/results.json` and the parent
workspace's `docs/performance.md`. These checks have different guarantees:
urc still lacks rustc's full borrow and lifetime checks.

The latest forced check passed all 219 units with zero cached in 78.03 seconds
(`.igel/urc-perf/workspace-check-native-dependencies.log`). It overlapped
compiler tests, so it is a correctness gate and is not a new speed comparison.

After the compiler-speed changes, an isolated comparison passed all 219 units
with zero cached in 55.226 seconds of whole-command wall time. Cargo/rustc took
22.730 seconds. Cached medians were 0.164 and 0.184 seconds respectively, across
three alternating repetitions. Results are in
`.igel/compiler-bench/20261101-013023/results.json`; the earlier measurements
above are historical snapshots.

The compiler test suite passes, including 43 compilation regressions,
six channel tests, a stdin pipeline test, and the host procedural-macro test.
The channel and stdin tests exercise the bundled implementations with host
synchronization and buffering primitives. The native suite is enabled on Apple Silicon and x86-64 macOS/Linux hosts;
All 66 native programs pass on Apple Silicon. Eleven ABI/runtime tests cover optimized
C interoperability, argument spills, float aggregates, large returns, function
pointers, statics, allocator dispatch, explicit destructor calls and atomic updates under thread contention. Both Apple architectures are cross-linked. A two-package
Igel integration test compiles and runs a native executable with embedded hyprlnk.
A separate three-crate test carries a native static archive and Apple framework
through dependency metadata, cross-links both Apple architectures, and executes
the host result. Native search paths are recorded as absolute paths; referenced
archives and dependency metadata must remain available for the final link.

Procedural attribute macros, function-like macros, and derives can run in the host toolchain's
`libexec/rust-analyzer-proc-macro-srv`. The bridge currently supports JSON
protocol version 6 and requires macro dylibs built with the matching host rustc.
Registered host derives take priority over the legacy placeholder implementations.
Missing servers, incompatible protocols, and macro panics produce diagnostics.
Configured attributes, excluded fields/variants, token groups, and transitive
macro dependencies are covered by the host-macro integration test.

This command checks source and emits metadata. Native workspace executables
still require validation: the bundled standard library has incomplete OS
implementations. Subsequent [runtime work](native-runtime-and-progress-2026-11-04.md)
implements Unix file I/O (including positioned operations and timestamps),
process creation/pipes and clocks. Pre-exec/uid/gid setup remains unsupported,
and full native Igel self-hosting remains incomplete.
Panic-hook registration is available, but panic dispatch and unwinding still
require runtime work before native workspace programs can rely on them.

Constant allocations containing string/function references now preserve
relocations, including `igel_bench::tool::SCRUB` and Crossbeam's `Deferred::NO_OP`.
Crossbeam's asserted buffer layout and the iterator `MERGE_BY` constant also
evaluate. Target-aware `OffsetOf`, imported trait constants, SIMD-sized arrays,
loop-generated tables and const raw-pointer metadata are supported. Const
closures preserve function-pointer relocations, including thread-local
initializers. Methods in const impls and TypeId equality evaluate at compile
time. SIMD shifts, casts, arithmetic and the `SpecExtend::extend` iterator
specialization compile. Explicit drops cover arrays, slices, enum variants and
slice tails; `mem::drop` also works through a function pointer. General automatic
scope cleanup is still incomplete. The self-build compiles and links
`igel-bench` and `hyprlnk`. Dependency impl visibility now keeps downstream
implementations from changing inference inside alloc's string-joining code.
An earlier native attempt stopped at coroutine MIR in reqwest and trapped while
rendering `igel-bench --help`; `.igel/urc-perf/igel-bench-native-help.log` retains
that historical failure. Subsequent [runtime fixes](native-runtime-and-progress-2026-11-04.md)
allow the complete root build, all six tool help/version checks, and native C
linking to pass. Native Igel self-hosting still needs process-hook and heap cleanup
fixes.

Native code generation supports `aarch64-apple-darwin`, `x86_64-apple-darwin` and
x86-64 Linux. Apple arm64 uses baseline ARMv8-A instructions, without M5-specific
ISA requirements. Formatting, string/byte literal patterns, and selected
comment-only register barriers now run in native tests. Automatic cleanup is
implemented with known partial-move/coroutine/lifetime limits. Full language and
runtime parity still needs broader coverage; successful metadata checking or
linking alone does not establish complete executable correctness.

With `--compiler urc`, target crates use urc. A compiler error in one of
those crates fails the check. Host units, including build scripts, procedural
macro libraries, and their host dependencies, use the host rustc. Macro libraries
are expanded through the matching toolchain's proc-macro server.

For compatible metadata-only graphs, `igl check --compiler urc` publishes
source interfaces and checks the requested crates in one shared compiler
context. Every requested crate's bodies are checked; cached interfaces and
successful build events are committed only after validation succeeds. Host
build tools keep their ordinary scheduling. Each producer retains its cfgs,
edition, environment, working directory and exact dependency aliases.

Private interface snapshots prevent concurrent builds from replacing inputs
under the checker. Failed publications are discarded. Mixed targets, repeated
source roots and unsupported compiler wrappers retain ordinary per-crate
checking. Set `IGEL_URC_BATCH=0` to select it explicitly. Native builds always
use the native compilation path.

URC's dep-info currently lacks a complete source read set, so Igel retains
package-wide source fingerprints rather than treating only the root file as
an incremental dependency. Full borrow/lifetime checking is still missing.

This lets the workspace use working host build tools while bringing up urc's
target compiler and runtime independently.

---

## 4. Diagnostics & Debugging Flags

When debugging compiler internals or investigating how `urc` resolves types in a given crate, several inspection flags are built-in:

### Phase Timings: `--urc-time`
Prints the exact wall-clock time spent in each pipeline phase:
```bash
urc src/main.rs --urc-time
```
Output:
```
time:   326.64ms  parse, expand, resolve
time:   163.92ms  lower to HIR
time:   794.62ms  type check
time:     1.35ms  build MIR, collect instances
time:     0.03ms  code generation
time:     3.10ms  link
```

### Definitions Dump: `--urc-dump=defs`
Dumps all resolved `DefId`s, module trees, visibility, and macro definitions after name resolution:
```bash
urc src/lib.rs --urc-dump=defs
```

### HIR Dump: `--urc-dump=hir`
Dumps the desugared High-Level Intermediate Representation:
```bash
urc src/lib.rs --urc-dump=hir
```

### Types Dump: `--urc-dump=types`
Dumps the inferred type of every local variable and expression across all function bodies:
```bash
urc src/lib.rs --urc-dump=types
```

### MIR Dump: `--urc-dump=mir`
Dumps the monomorphized MIR control-flow graphs, basic blocks, places, and statements:
```bash
urc src/main.rs --urc-dump=mir
```

### Internal Environment Variables
- `URC_DEBUG_SOLVER=1`: Dumps every trait evaluation obligation attempted by the solver, indented by depth.
- `URC_DEBUG_METHOD=<name>`: Traces autoderef steps and trait evaluation candidates for a specific method call.
- `URC_DEBUG_ENV=<filter>`: Displays the elaborated where-clauses and normalized projection bounds for an item's parameter environment.
