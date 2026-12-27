# URC — Ultra Rust Compiler

`urc` is a high-throughput Rust compiler built for one job: making [Igel](https://github.com/runepm/igel)'s edit-compile-test loop as fast as physically possible.

It emits native instructions directly without LLVM. **Hyprlift** supplies bounded function-local optimization in debug and release builds; compatible Igel builds share one frontend across their target crates. A generated 202-package native debug build fell from **25.79 s to 1.99 s**, versus Cargo/rustc's **4.36 s** on this machine. See the [measurements and limitations](docs/native-workspace-performance.md) and [architecture](docs/hyprlift.md). It remains experimental: full native Igel self-builds and complete language coverage are unproven. Borrows and lifetimes are checked, but not yet everything rustc refuses is: use `igl check --compiler rustc` in CI.

Release progress and open blockers: [urc release-readiness roadmap](ROADMAP.md).
It separates verified native behavior from the language, safety, standard-library
and platform work still needed for broad Rust compatibility.

Programs use the standard library of the installed toolchain, compiled from its `rust-src`.
Panics unwind, and build scripts and procedural macros are compiled with `urc` as well. rustc's
own source, Bun's Rust source and 280 of the most used crates, dependencies included, compile without errors and
with all checks, borrow checking among them. What's still missing is in the roadmap.

## Why `rustc` debug builds are slow, and what `urc` does about it

When running `cargo build` in debug mode, time is lost in two bottlenecks:

1. **Frontend bookkeeping and serialization**: Recursive macro expansion, incremental dependency graph tracking, query caches, and borrow-checking thousands of functions that haven't changed.
2. **LLVM code generation**: Even at `-O0`, LLVM constructs heavy SSA intermediate representations, executes instruction selection (SelectionDAG / GlobalISel), runs register allocation, and emits machine code through MC. LLVM is an optimizer; it was never designed for sub-second edit-compile loops.

`urc` replaces both:

- **Direct machine code generation**: Emits AArch64 and x86-64 machine instructions, Mach-O objects on macOS, and x86-64 ELF objects on Linux in a single pass straight from MIR. No LLVM, no intermediate textual IR, no register allocation thrashing.
- **Stackless async code generation**: `async fn`, async blocks and `.await` lower to inline future frames with state dispatch, fresh poll contexts and conditional cleanup on completion or cancellation. MIR and layout share frame descriptions, and cleanup skips fields that cannot need dropping. Frames hold only what's needed after an `.await`, and values that never exist together share space.
- **Data-oriented, parallel frontend**:
  - Lock-free, sharded symbol table with pre-interned keywords (keyword checks are single integer comparisons).
  - Whole-crate flat span space (`u32` byte-offset pairs + syntax context).
  - Parallel file discovery and parsing across all available cores using `rayon`.
  - Arena-allocated HIR (`ExprId`, `PatId`) with desugared control flow (`for`, `while let`, `?`, `async`).
  - Fast unification-based type checking and trait solver with eager projection normalization.
- **Safety checks**: `urc` checks types, trait bounds, unsafe operations, moves, borrows, lifetimes and destructors before it optimizes. Some programs that rustc refuses are still accepted; the [roadmap](ROADMAP.md#release-blockers-in-priority-order) lists which. Use `igl check --compiler rustc` for full checking today.

## Performance Snapshot

The [workspace/std stability report](docs/stability-2026-11-04.md) records a fresh
220-unit Igel workspace check and installed core/alloc and bundled std source checks.
Its upstream std failures are superseded by the newer upstream report above.

The [shared native workspace comparison](docs/native-workspace-performance.md) records an 8–13× improvement over previous urc on generated multi-crate builds, including successful executable checks. These small-crate workloads demonstrate reduced repeated frontend work; they do not establish millisecond compilation for arbitrary crates or release runtime parity. Cached build latency is broadly similar to previous urc.

The earlier [hyprlift backend comparison](docs/hyprlift-performance.md) measures standalone fresh-process object and executable compilation at O0/O2, before workspace sharing; those total times were broadly unchanged.

Historical frontend measurements for standard library source (Rust 1.98.1 `rust-src`). These library invocations emit source-backed metadata, not a complete native standard library; their almost empty codegen phases do not measure full native compilation:

### `core` (54,000+ lines):
```
$ urc --edition=2024 --crate-name=core --crate-type=lib library/core/src/lib.rs --urc-time

time:   314.21ms  parse, expand, resolve
time:   148.09ms  lower to HIR
time:   449.83ms  type check
time:     0.96ms  build MIR, collect instances
time:     0.04ms  code generation
--------------------------------------------------
Total:  ~913 ms (0 errors)
```

### `alloc` (collections, BTreeMap, LinkedList, Vec, VecDeque, string formatting):
```
$ urc --edition=2024 --crate-name=alloc --crate-type=lib --sysroot ~/.rustup/toolchains/... library/alloc/src/lib.rs --urc-time

time:   326.64ms  parse, expand, resolve
time:   163.92ms  lower to HIR
time:   794.62ms  type check
time:     1.35ms  build MIR, collect instances
time:     0.03ms  code generation
--------------------------------------------------
Total:  ~1.28 s (0 errors)
```

These numbers measure parsing, expansion, type checking and metadata emission.

## Pipeline Architecture

```
source
  │
  ▼
[ urc-span ]     Global source map, interned symbols, diagnostics
  │
  ▼
[ urc-syntax ]   Lexer & recursive-descent Pratt parser (glued punctuation, backtrack-free)
  │
  ▼
[ urc-resolve ]  Parallel file loader, CFG expansion, macro engine (MBE + builtins), DefId resolution
  │
  ▼
[ urc-hir ]      Arenas for desugared item and function bodies
  │
  ▼
[ urc-ty ]       Type inference (unification), method resolution, trait solver & normalization
  │
  ▼
[ urc-mir ]      Build requested function bodies, layouts and const evaluation
  │
  ▼
[ hyprlift ]       Bounded local propagation and control-flow simplification
  │
  ▼
[ urc-codegen ]  Direct native emission; new call/static/drop requests feed the queue
  │
  ▼
[ hyprlnk / cc ]   Binary linkage
```

### Crates Breakdown

| Crate | Responsibilities |
|---|---|
| [`urc-span`](crates/urc-span) | Session options, byte-offset source map, target specs, lock-free symbol table, diagnostics reporter. |
| [`urc-syntax`](crates/urc-syntax) | Lexer with rustc-compatible token gluing (`>>=`, `..=`), recursive-descent parser with Pratt expression parsing. |
| [`urc-resolve`](crates/urc-resolve) | Multi-core out-of-line module reader, `cfg` evaluator, declarative macro expander (`macro_rules!`), fixed-point import resolver. |
| [`urc-hir`](crates/urc-hir) | Desugared High-Level Intermediate Representation stored in compact index arenas. |
| [`urc-ty`](crates/urc-ty) | Type interner, shallow inference context, autoderef/autoref, closure capture analysis, trait goal solver. |
| [`urc-mir`](crates/urc-mir) | Demanded generic function bodies, places, control flow, layouts and const evaluation. |
| [`hyprlift`](crates/hyprlift) | Bounded function-local optimization; shares the existing instruction encoders through the native backend. |
| [`urc-codegen`](crates/urc-codegen) | Shared MIR emitter, AArch64/x86-64 instruction encoders, Mach-O/ELF writers and linker driver. |
| [`urc`](src) | CLI driver accepting rustc-compatible flags. |

## Building & Testing

Prerequisites: A working Rust toolchain (1.89+).

```bash
# Build release compiler
cargo build --release

# Run unit and integration tests
cargo test --all-targets

# Run the run-pass test suite (compiles & runs executables)
cargo test --test run_pass
```

## CLI Usage

`urc` accepts standard `rustc` CLI options, making it a drop-in driver for build runners:

```bash
# Compile a single file to an executable
urc --edition=2024 main.rs -o main

# Compile a library crate
urc --crate-name=foo --crate-type=lib --edition=2024 src/lib.rs -o libfoo.rlib --urc-time

# Print compiler pass timings
urc main.rs --urc-time

# Inspect definitions or HIR dump
urc src/lib.rs --urc-dump=defs
```

Supported flags include:
- `--crate-name <NAME>`
- `--crate-type <bin|lib|rlib|staticlib|cdylib>`
- `--edition <2015|2018|2021|2024>`
- `--emit <link|obj|metadata|dep-info>`
- `-o <FILE>`, `--out-dir <DIR>`
- `--cfg <SPEC>`
- `--extern <NAME=PATH>`
- `-L [<KIND>=]<PATH>`
- `-C <opt-level|linker|link-arg|panic>`
- `--sysroot <PATH>`
- `--target <TRIPLE>`
- `--urc-time` (prints millisecond breakdown per pipeline phase and hyprlift function/block statistics)

## Integration with Igel

`urc` is designed to be orchestrated by `igl`:

1. `igl` evaluates the crate graph and invokes `urc` for debug builds.
2. With `--compiler urc`, every crate uses urc, build scripts and procedural macros included (`IGEL_URC_HOST=rustc` keeps rustc for those).
3. Metadata-only workspace checks share one compiler context, preserving producer cfgs, editions, environments and dependency aliases. Every requested crate is checked before results enter the cache; `IGEL_URC_BATCH=0` selects per-crate checks.
4. Procedural macros are loaded by the compiler itself, or run in the toolchain's proc-macro server if rustc compiled them.
5. Final object files link through the embedded linker or the system linker.

## Roadmap

- [x] Milestone 1: Rust 2024 parser and cross-edition regression corpus.
- [x] Milestone 2: Minimal `#![no_core]` binaries compile, link, and run.
- [x] Milestone 3: Frontend checking and source-backed metadata for `core` (historical snapshot: <1s).
- [x] Milestone 4: Frontend checking and source-backed metadata for `alloc` (historical snapshot: ~1.2s).
- [x] Milestone 5: Standalone binary executable generation with direct AArch64/x86-64 machine code and `#[panic_handler]`.
- [x] Configured upstream `std` source sysroot and native workload execution (macOS arm64).
- [x] Selected upstream std integration tests execute with the native test harness.
- [ ] Milestone 6: Complete std conformance and serialized checked multi-crate metadata.
- [x] Compile the sources of rustc and Bun; the resulting rustc checks `core`.
- [ ] Build and execute complete Bun and rustc with Igel and URC. See the [upstream build checkpoints](ROADMAP.md#upstream-build-checkpoints).
- [x] Milestone 7: Top 100 crates.io packages compiling natively.
- [x] Milestone 8: Native AArch64 machine code generation on macOS.
- [x] Demand-driven native emission and initial hyprlift optimization tier, including native staticlib output.
- [x] Automatic lexical cleanup and unwinding.
- [x] Borrow and lifetime checking through calls, closures and destructors.
- [ ] The rest of rustc's lifetime checking: annotations in bodies, function pointers, async bodies.
- [ ] Content-addressed per-function machine code cache and serialized checked interfaces.

## License

Licensed under either of [MIT](LICENSE-MIT.md) or [Apache-2.0](LICENSE-APACHE.md) at your option.
