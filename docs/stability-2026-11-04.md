# Workspace and standard-library stability, 2026-11-04

The Igel workspace check now succeeds with a fresh target directory and
`--rebuild-all`: 220 compilation units, zero cache hits. The earlier attempt
failed on unresolved libc imports before reaching most workspace code. Native
compilation also now completes the final `igl` link after the
[root-build performance fixes](root-workspace-performance-2026-11-04.md).
Subsequent [runtime and progress fixes](native-runtime-and-progress-2026-11-04.md)
make startup checks and native C linking pass. Native Igel's own build operation
still has a heap cleanup defect; full native self-hosting remains incomplete.

## Fixed failures

- Target cfg probes now use the selected compiler's command construction,
  including the embedded urc dispatch marker and sysroot. Alternate compiler
  cfg caches are separated from host rustc and invalidated by compiler identity.
  Unix target and host build dependencies are no longer silently omitted.
- Explicit `extern crate` aliases are recorded in each producer's extern
  prelude. This preserves hashbrown's `alloc as stdalloc`, prevents aliases from
  leaking to consumers, and makes `extern crate self as core` use the current
  core rather than loading another copy with different language-item identities.
- Lazy crate discovery checks the producer's alias table. An unresolved import
  awaiting macro expansion cannot load an unrelated registry crate with the
  same name, as happened with serde_json's `serde_core as serde`.
- Parameter environments no longer hold a blocking OnceLock initializer while
  asking queries that can re-enter that environment. Constant evaluation defers
  on a cycle; no empty environment is cached as a successful answer. The installed
  alloc source previously hung in a constant argument in its `Recyclable` impl;
  it now completes with both one and four workers.
- Imported macro preludes are scoped to their producer, including implicit
  core/std imports. Ordinary dependency exports cannot replace another crate's
  `panic!`. Qualified misses remain errors. `local_inner_macros` qualifies helper
  calls from the macro definition while preserving captured caller tokens.
  Direct no_std dependencies load core before constructing their macro prelude.
- Import resolution reports progress only when discovery makes a crate visible.
  Repeatedly finding an inaccessible, globally loaded crate no longer keeps
  one-segment import resolution running forever.
- Bundled std re-exports core's `AssertUnwindSafe`, `UnwindSafe` and
  `RefUnwindSafe`, including their negative implementations. `catch_unwind`
  requires the unwind-safety bound. The bundled source also gained its std self
  alias and corrected string comparisons, allocator bounds, collection reserve
  placement, the unit-hasher constructor and file-descriptor trait imports.

## Validation

All of these passed on arm64 macOS:

- 53 compiler regression tests, including four added tests covering scoped
  aliases, pending aliases with a namesake decoy, unwind-trait identity/negative
  impls, explicit macro imports, qualified misses and local helper macros.
- Four source/deadlock tests: installed core, installed alloc with one/four
  workers, bundled std as a root, and an inaccessible dependency import. These
  compiler processes have deadlines so a regression fails instead of hanging CI.
- All 80 native run-pass fixtures at O0 and O2 (160 compile/execute checks),
  eleven ABI/runtime tests, three native dependency tests, seven hyprlift driver
  tests, the workspace batch test and the host procedural macro test.
- Nine Igel native integration tests, including a new platform-gated dependency
  shared by a target executable and a rustc-compiled host build script; both
  initial and cached builds execute the output.
- Thirteen toolchain unit tests and whitespace checks.

The installed-source tests skip with an explanation if rust-src is absent.
Library metadata emission here validates frontend behavior; it is not evidence
of a complete native replacement standard library or complete Rust safety checks.

To reproduce the focused tests:

```sh
cargo test --offline --manifest-path urc/Cargo.toml \
  --test compile --test batch --test sysroot --test proc_macros
cargo test --offline -p igel-cli --test urc_native
cargo test --offline -p igel-common --lib toolchain::tests
```

To check the actual workspace using the embedded compiler:

```sh
cargo build --offline -p igel-cli
IGEL_HOME=/path/to/writable/populated/cache target/debug/igl check \
  --workspace --compiler urc --offline --locked --rebuild-all \
  --target-dir /tmp/igel-urc-check
```

Host build scripts and procedural macros still use rustc. The cache must contain
the locked registry sources/index entries; fetching those is separate from
compiler validation. Local detailed logs and command/exit-status records are
under `.igel/urc-stability/` at the Igel workspace root. The check after macro
fixes took 12.40 seconds end to end, with 11.96 seconds reported for the build.
The final embedded-compiler run also passed with 220 rebuilt units and zero cache
hits, taking 23.95 seconds end to end (21.89 seconds reported for the build).
These are validation runs with different compiler invocations and machine load,
not a controlled speed comparison.

## Remaining observed blockers

The earlier arm64 branch-range link failure is fixed for this workspace. The
exact root build and both forced-rebuild controls now complete all 220 units.

At this report's initial snapshot, generated `igl --version` and `hyprlnk
--version` failed with SIGSEGV and `igel-bench --version` with SIGTRAP. Subsequent
[runtime fixes](native-runtime-and-progress-2026-11-04.md) make all six help/version
checks and native C linking pass. Igel's own native build operation still needs
process-hook and heap-cleanup fixes; object emission alone does not establish
complete executable correctness.

The full installed upstream std source was also attempted with explicit core,
alloc, cfg-if and hashbrown interfaces and the `backtrace_in_libstd` cfg from its
build script. Core, alloc, cfg-if and hashbrown metadata compilation succeed.
Upstream std now terminates with a duplicate `DLSYM` static diagnostic from its
opaque `weak` macro, instead of the import-resolution hang. Opaque macro item
hygiene is the next observed frontend blocker. These attempts do not establish
full upstream std compilation or a production-ready native runtime.
