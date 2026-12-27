# Native upstream standard library, 2026-11-10

URC now compiles and executes native programs using upstream Rust **1.98.1
core, alloc and std sources** in an opt-in Unix, `panic=abort` configuration.
This goes beyond the earlier metadata probe: the tested programs use upstream
runtime startup, allocation, collections, I/O, processes, threads and sockets.
It does not establish complete std API coverage or release readiness.

## Prepare and use

Run from the Igel repository root with Rust 1.98.1 selected:

```sh
rustup component add rust-src
cargo build --manifest-path urc/Cargo.toml --bin urc
cargo build -p igel-cli
python3 urc/tools/prepare_upstream_std.py \
  --urc urc/target/debug/urc --output .igel/upstream-std

urc/target/debug/urc --sysroot "$PWD/.igel/upstream-std" \
  --edition=2024 -Cpanic=abort path/to/main.rs -o program

IGEL_URC_SYSROOT="$PWD/.igel/upstream-std" \
  CARGO_ENCODED_RUSTFLAGS='-Cpanic=abort' \
  target/debug/igl build --manifest-path /path/to/project/Cargo.toml --compiler urc
```

Preparation requires a new or empty output directory. Add `--offline` when the
locked registry sources are cached. It checks every producer using urc before
publishing the completed preparation report. It never modifies the installed
toolchain. Std source dependencies are pinned to cfg-if 1.0.4, hashbrown 0.17.1,
libc 0.2.185 and rustc-demangle 0.1.28; std_detect, unwind and panic_abort come
from rust-src. Backtraces name functions through `dladdr`; they have no files or lines yet.

The output contains checked **source interfaces**, not precompiled rustc std
libraries. URC loads those exact producers and emits the functions needed by
each executable itself. There is no rustc fallback for target std compilation.
Absolute references to rust-src, registry packages and producer interfaces must
remain available. This is a local development sysroot, not a relocatable release
package. Existing builds continue to use bundled std until a prepared sysroot
is selected.

`IGEL_URC_SYSROOT` selects libraries for urc target compilation. Host build
scripts, procedural macros and their dependencies retain rustc and its standard
library. Proc macros use the host toolchain's macro server even when the target
source sysroot has no host tools. Igel fingerprints the selected interfaces and
library source trees so edits invalidate compiled artifacts and remembered tests.

## Compiler fixes

- Exact std dependency interfaces load before implicit alloc/core discovery.
  Renaming core to rustc_std_workspace_core preserves its producer identity;
  downstream crates retain the producer edition. This prevents two incompatible
  copies of language items such as Sized and PointeeSized.
- Native entry uses upstream `std::rt::lang_start` with main's real return type,
  argument vector and exit status. Upstream runtime cleanup flushes stdout.
- Source panic runtime definitions are emitted for rustc_std_internal_symbol
  references. The catch_unwind intrinsic runs its callback only in abort mode;
  a panic still invokes the hook and aborts the process.
- Thin-pointer masking, supertrait vtable upcasts and constant addresses of DST
  tail fields support paths reached by std errors and process spawning.
- Method lookup respects receiver order across inherent and trait methods.
  Normalized aliases retain inherent-method precedence. Calls to borrowed
  methods through existing mutable references reborrow their receivers. This
  fixes both a recursive FileDesc::read_to_end and skipped parser destructors
  that left empty HTTP headers in an otherwise valid response.
- Integer-power intrinsics handle the complete i32 exponent range. Common
  scalar float math intrinsics use the platform libm ABI.
- The compiler no longer advertises target_thread_local without native TLS
  relocations. Upstream std selects its pthread-key implementation instead;
  requesting a native thread-local static produces an explicit error.

## Executable validation

```sh
cargo test --manifest-path urc/Cargo.toml --workspace --all-targets
cargo test -p igel-cli --test urc_native
cargo test -p igel-common --lib
python3 urc/tools/upstream_std_smoke.py \
  --urc urc/target/debug/urc --sysroot .igel/upstream-std \
  --report .igel/upstream-std-smoke.json
python3 urc/tools/upstream_igel_smoke.py \
  --igl target/debug/igl --urc urc/target/debug/urc \
  --sysroot .igel/upstream-std --report .igel/upstream-igel.json
python3 urc/tools/network_smoke.py \
  --igl target/debug/igl --urc urc/target/debug/urc \
  --sysroot .igel/upstream-std --report .igel/upstream-http.json
```

All child compiler and executable processes in these gates have deadlines.
Native execution evidence is on **macOS arm64**, with rustc controls:

| Gate | Scope |
| --- | --- |
| Upstream std | 40 build variants and 48 executions across rustc/urc, Rust 2021/2024, O0/O2. Collections, HashMap randomness, synchronization, channels, worker TLS isolation/destructors, successful catch_unwind, panic hook/abort, files, directory entries, seeking, errors, Unix sockets, subprocess output, clocks, TCP/UDP, DNS, LazyLock, float math and aggregate main termination/flush. |
| Igel integration | Batching enabled/disabled; local target dependency, rustc host build dependency, proc macro, generated source, native Unix sockets, cached rebuilds and std interface invalidation. Twelve checks. |
| HTTP ecosystem | Locked ureq 3.4.2 without default features, ureq-proto 0.6.4, http 1.5.0 and httparse 1.10.1. Debug/release, batching enabled/disabled, plus rustc controls. Six combinations exchange real loopback GET, redirects, chunked responses and POST bodies. |
| Compiler regressions | 113 native run-pass programs at O0/O2, producer/source-sysroot identity checks, direct runtime intrinsic comparisons and the existing compiler/runtime suites. |

The final full compiler workspace/all-targets command passes **163 test
functions**. The Igel native integration suite passes **19**, and igel-common's
library suite passes **91**. Modified Rust files pass rustfmt; Python scripts and
the CI workflow pass syntax checks.

Local commands, compiler hashes, preparation inputs and outputs are retained
under `.igel/upstream-std-2026-11-10/` in the parent checkout. Final reports are
`validated-sysroot/build-report.json`, `upstream-std.json`, `upstream-igel.json`
and `upstream-http.json`; `validation.json` summarizes the results. CI pins the matching Rust version and runs these
gates on macOS, uploading JSON evidence. The hosted CI run still needs to execute.

## Remaining release gaps

- **Unwinding is unimplemented.** Use `-Cpanic=abort`; catch_unwind cannot
  recover from panics. Runtime panic source locations are still incomplete.
- **Native TLS is unimplemented.** Worker pthread-key TLS isolation and
  destruction pass. This upstream fallback does not destroy main-thread TLS
  on ordinary process exit on the tested host. The bundled runtime's main TLS
  cleanup tests do not establish this behavior for upstream std.
- Files and lines in backtraces, the complete upstream std test suite,
  remaining intrinsics and const-evaluation cases (including constant supertrait
  upcasts), and the broader Unix/non-Unix target matrix remain open.
- HTTPS, async runtimes and most registry crates have not been validated by
  these gates. Passing the configured std workloads does not imply compatibility
  with every method or every crate.
- Borrow/lifetime checking, portable serialized metadata, installed sysroot
  distribution and native compiler self-hosting remain separate release blockers.

The historical bundled-runtime audit is
[standard library and networking](std-networking-2026-11-10.md). The maintained
release requirements are in [ROADMAP.md](../ROADMAP.md).
