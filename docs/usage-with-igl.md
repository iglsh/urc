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
per-crate invocations. Build scripts and procedural macros are compiled with URC
too; `IGEL_URC_HOST=rustc` has rustc compile them. Wrapped/sandboxed jobs, mixed targets, repeated roots and explicit
`no_core` roots use the per-crate path.

### Key Differences from `rustc`:
- **Borrow checking**: `urc` checks borrows and lifetimes, but still accepts some programs that rustc refuses (see the [roadmap](../ROADMAP.md)). `igl check --compiler rustc` has the last word.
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

Without `--sysroot`, `urc` uses the toolchain that `rustc` in the path is of, and compiles
the standard library from its `rust-src`. The first compilation prepares that under
`~/.cache/urc`, on Windows `%LOCALAPPDATA%\urc` (`URC_CACHE_DIR` is another place); on macOS it's then kept as a memory
image, which makes the following ones start with the library already compiled:

| Variable | Effect |
| --- | --- |
| `URC_IMAGE=off` | Neither uses nor makes images. |
| `URC_IMAGE=wait` | Waits for a missing image to be made rather than doing without. |
| `URC_BUNDLED_STD=1` | Uses the small standard library that comes with URC. It only aborts on panics. |

As with rustc, a stable toolchain means no `#![feature]` (`E0554`) and no unstable library
items (`E0658`) unless `RUSTC_BOOTSTRAP=1` is set.

---

## 3. Workspace Integration and Host Compilation

URC's `.rmeta` files refer to the source files of a dependency and record its cfgs, edition and
the artifacts of its own dependencies. Paths in them are absolute, so packages can be compiled
from different directories, but the sources and artifacts have to stay where they are.

By default Igel compiles everything a build needs in one compiler process. Each crate keeps
its own cfgs, edition, environment, working directory and names of dependencies. If a crate
doesn't compile, it's tried again in a process of its own, and with `--no-fail-fast`
`igl test` still builds and runs the other targets. `IGEL_URC_BATCH=0` starts one process per crate.

What was checked, and what is known not to work, is in the [roadmap](../ROADMAP.md).

Native code generation supports `aarch64-apple-darwin`, `x86_64-apple-darwin` and
x86-64 Linux. Apple arm64 uses baseline ARMv8-A instructions, without M5-specific
ISA requirements. Formatting, string/byte literal patterns, and selected
comment-only register barriers now run in native tests. Automatic cleanup is
implemented with known partial-move/coroutine/lifetime limits. Full language and
runtime parity still needs broader coverage; successful metadata checking or
linking alone does not establish complete executable correctness.

With `--compiler urc`, URC compiles every crate: those of the target, build scripts, and
procedural macros with their dependencies. URC loads the macros' dylibs itself. For a toolchain
whose macro bridge it doesn't know, such as 1.88, and with `IGEL_URC_HOST=rustc`, rustc compiles
the host crates and macros run in the toolchain's `libexec/rust-analyzer-proc-macro-srv`.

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
