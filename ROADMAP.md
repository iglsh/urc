# URC (Ultra Rust Compiler) release readiness

Updated 2026-12-13 (caller locations, abort-mode payloads and integer intrinsics). **Status: experimental; not a rustc replacement for release
builds or safety checking.** The goal is broad Rust compatibility with fast
compilation. A supported program must execute correctly, not merely compile.

This is the maintained progress checklist. A checked item means the stated
scope has reproducible evidence; it does not imply complete language support.
There is no meaningful percentage of “all Rust” covered by the current tests.

Latest rename and compatibility validation: [URC report](../docs/urc-validation-2026-12-10.md).
The upstream-std, panic-abort native host passes the bounded compiler-host smoke gate.

## Current priority

Correctness and stability come first. Performance tuning is deferred until the
required language/runtime behavior and release gates work reliably. Do not
substitute successful linking, shorter deadlines or skipped cleanup for
correct executable behavior.

## Verified foundation

- [x] Independent lexer, parser, macro expansion, name resolution, HIR, type
  inference, MIR, monomorphization and direct native emission.
- [x] Native AArch64 and x86-64 Mach-O emission; x86-64 ELF backend exists.
  Latest execution validation is on macOS arm64; cross-linking is also tested
  for macOS x86-64. Linux and Windows release readiness is not established.
- [x] Igel source-interface batching and native workspace builds. On Apple
  Silicon, `target/debug/igl b --compiler urc` built 237 units with no cache
  hits using embedded URC. The generated Igel binary reports its version.
  Host build scripts and proc macros still run through rustc. A cold-cache
  second-stage build using the URC-built Igel binary now compiles and runs
  a one-package smoke project in 102 seconds. The earlier binary exceeded
  120 seconds on the same check. Native code generation uses the
  compiler's hash tables for type identity, worklists and symbol lookups.
- [x] 155 native program fixtures at O0 and O2: 310 compile/execute checks.
  Coverage includes generics, trait objects, async state machines, closures,
  boxed `FnOnce`, partial moves, destructors, allocation cleanup and constants.
- [x] 54 compile regressions, compiler unit tests, 12 native ABI tests and
  invalid-program comparisons with rustc. Full compiler workspace/all-targets
  validation passes 170 test functions; the separate Igel native suite passes
  19 and igel-common passes 91.
- [x] Checked Rust 1.98.1 source sysroot for upstream core/alloc/std and exact
  dependency interfaces. Native workloads pass with aborting panics on macOS
  arm64: 40 rustc/urc build variants and 48 executions in Rust 2021/2024,
  O0/O2. The complete upstream std test suite and native TLS remain open.
- [x] Filesystem, process, threads/channels, time and standard-input regression
  tests exist for implemented bundled-runtime behavior. Full API parity is open.
- [x] Direct-precision float parsing, float constants and casts, and immutable
  float promotion; regressions include double rounding and expired stack data.

Evidence: [float correctness](../docs/compiler-floating-point-2026-11-06.md),
[ownership cleanup](../docs/compiler-cleanup-2026-11-06.md),
[opaque types](../docs/compiler-opaque-aliases-2026-11-05.md), and
[runtime work](docs/native-runtime-and-progress-2026-11-04.md).

## Current work: executable behavior

- [x] Real Unix terminal detection for stdin/stdout/stderr, locked streams,
  files and owned/borrowed descriptors; terminal, pipe and file cases agree
  with rustc at O0/O2.
- [x] Native third-party color-library tests cover `NO_COLOR`, `CLICOLOR`,
  `CLICOLOR_FORCE` and explicit overrides, with shared compilation enabled
  and disabled, in debug and release profiles.
- [x] Native `igl` displays automatic terminal colors and honors redirection
  and explicit color flags. Native `help build` now completes.
- [x] Unix `pre_exec` callbacks execute in the child after stdio/cwd setup,
  in registration order. Error propagation, repeated commands and descriptor
  cleanup are tested against rustc. Commands without callbacks retain the
  `posix_spawn` path. `uid`, `gid` and `exec` parity remain open.
- [x] Promote immutable unit-enum tables and implicit constant method
  receivers. Tests overwrite the old stack frame before using returned tables
  and iterators; mutable receivers retain their runtime storage.
- [x] Real locked Clap sources exercise bool/enum/floating parsers and help
  rendering. This caught the expired literal-array iterator behind the native
  `igl help build` crash.
- [x] Add a bounded executable release gate:
  [`tools/release_smoke.py`](tools/release_smoke.py). The rustc-built host
  passes all eleven checks; the native-built tool passes version/help/project
  discovery/metadata/tree plus direct compiler and generated-program checks.
- [x] Thread-local values are isolated across OS thread reuse and destroyed on
  thread exit. Lifecycle tests cover non-Send values, nested initialization,
  reentrancy and access during destruction; Cell/RefCell setters skip initializers.
- [x] Rust thread IDs are not recycled and remain stable during destruction.
  Requested thread stack sizes are applied, with platform rounding and errors.
- [x] Native main honors ExitCode, Result and custom Termination (including
  aggregate returns), and destroys main-thread TLS on normal return. Native
  object emission rejects invalid main signatures.
- [x] Boolean-condition and short-circuit temporary cleanup matches the tested
  Rust 2021/2024 cases and fixes the RefCell panic in native inference fallback.
- [x] Consuming pattern and boxed-pointee captures transfer ownership into
  closures. Borrowed/Copy/wildcard patterns retain borrowing, including match
  ergonomics and mutable reference bindings. Destructor tests agree with rustc.
- [x] Match guards inspect bindings before ownership transfers. False guards
  preserve owned payloads for later arms or scrutinee cleanup, fixing a native
  compiler double free in associated-type normalization.
- [x] Native-built Igel compiles and executes 12 no-core fixtures at O0/O2
  (24 checks), including specialization. Repeated specialization runs also
  pass with allocator assertions and no allocator diagnostics.
- [ ] Native-built Igel reliably acts as its own compiler host across the full
  supported corpus. The former basic-program drop crash and allocator exit
  corruption are fixed; the std-based project gates below remain open.
- [x] The std-based native two-package project gates complete for a host built
  with upstream std and aborting panics. All eleven smoke checks passed on
  macOS arm64 with a 120-second deadline per command. General unwinding and
  self-hosting across the full corpus remain open.
- [x] Unix parking tokens survive wake-before-wait races, coalesce notifications
  and remain valid through cloned handles and ordinary Rust TLS destruction.
  Timed waits handle zero/large Durations with monotonic deadlines.
- [x] Preserve names through the Rust Thread API, including main and cloned
  handles after join. Scoped builders retain names/stack sizes and report setup
  errors instead of silently discarding their options.
- [x] Set OS-visible names for named and scoped workers on macOS and Linux,
  truncating to the platform byte limit while preserving the original Rust name.
  Executable comparisons with rustc cover macOS arm64 at O0/O2 in both editions.
- [ ] Complete thread API semantics: foreign-thread and unusual teardown
  combinations, initializer panic recovery once unwinding exists, and the wider
  platform matrix need further validation.
- [x] Bundled abort-mode panics invoke installed hooks with literal or
  formatted payloads. Unix hooks observe per-thread panic state and recursive
  panics terminate without re-entering the hook. Native test capture shares the
  formatted message with the hook. Differential execution covers macOS arm64
  at O0/O2 in Rust 2021/2024, including worker threads and hook removal.
- [x] Typed panic payloads reach bundled hooks through `panic_any`.
  `payload_as_str` recognizes borrowed and owned strings. In abort mode,
  `resume_unwind` preserves the payload for native test reporting and
  terminates without dispatching a hook or running the payload's destructor.
- [x] Native `#[should_panic(expected = ...)]` matches only the string payload.
  Source locations, internal protocol bytes and opaque payloads cannot
  satisfy a substring expectation.
- [x] Native Rust `#[track_caller]` and const evaluation preserve source
  locations across tested calls, macro expansions, trait dispatch and function
  pointer reification. Panic hooks report real files and positions. The
  differential fixture covers macOS arm64 at O0/O2 in both editions, with
  Intel macOS cross-link evidence.
- [x] A panic reached during constant evaluation reports a compile-time
  failure at the source location. Invalid constants and violated intrinsic
  preconditions leave no object file.
- [x] Preserve custom io::Error payloads, messages, types and source chains.
  Mutation, extraction, consuming downcasts, thread transfer and destruction
  agree with rustc in tested cases; invalid payload bounds reject before emission.
- [x] Classify Unix errno with platform constants and preserve OS messages/codes.
  Kind/Display/Debug comparisons cover 163 codes at O0/O2 in both editions.
- [x] Retry interrupted exact reads/full writes, preserve valid partial text on
  read failure, and propagate writer errors without hiding broken formatters.
- [x] Partial enum moves preserve ownership of unmoved payload fields. Nested
  variant guards, signed discriminants, boxed payloads, generic parameters,
  FnOnce captures, returns and reassignment have rustc comparison coverage.
- [x] Replacement through references/raw pointers destroys the old initialized
  value. Box reinitialization after moves restores pointee cleanup without
  destroying moved values twice. Generic, closure, pinned, partial enum and
  uninitialized-storage cases agree with rustc in both editions at O0/O2.
  Generated coroutine frames retain their own initialization/cleanup handling;
  async completion, cancellation and partial moves have the same comparison coverage.
- [x] Replace Unix TCP/UDP no-op sockets with real owned OS descriptors and
  IPv4/IPv6 name resolution. Data transfer, address fallback, nonblocking errors,
  shutdown, peeking, timeouts, cloning, descriptor transfer/closure and socket
  options have executable comparisons with rustc at O0/O2 in both editions.
- [x] Native `ureq` 3.4.2 (default features disabled) performs HTTP requests,
  redirects, chunked response reads and POST body round trips against a host
  peer. Debug/release and shared/per-crate compilation pass the pinned
  [`tools/network_smoke.py`](tools/network_smoke.py) gate. `LazyLock` and float
  `log` were missing std APIs found by this workload and now have regressions.
- [x] The same HTTP gate also passes using upstream std sources, in both
  profiles with batching enabled/disabled. Method receiver reborrowing preserves
  the parser's cleanup guard; scalar math intrinsics support upstream parsing.
- [x] Upstream `i128` and `u128` saturating add and subtract execute on native
  macOS arm64. The upstream std smoke gate compares signed bounds, unsigned
  carry/borrow and const evaluation with rustc at O0/O2 in both editions.
- [x] Funnel shifts and carryless multiplication use core's Rust fallback
  bodies in generated code and constant evaluation. Const evaluation rejects
  failed intrinsic assumptions and overlapping disjoint-OR operands before
  emitting an object.
- [x] Igel selects a prepared upstream sysroot using `IGEL_URC_SYSROOT` while
  host build scripts and proc macros retain rustc. Interface edits invalidate
  cached artifacts in shared and per-crate builds; twelve integration checks pass.
- [x] A locked Rust 2024 client with `serde` 1.0.230 (derive),
  `serde_json` 1.0.157 and `regex` 1.13.1 (default features) executes JSON
  round trips, rejects invalid JSON fields and captures Unicode text. On macOS
  arm64, `igl build --compiler urc --locked --offline --rebuild-all` passes
  in debug/release with a prepared upstream sysroot, aborting panics and
  `IGEL_URC_BATCH=0` or `1`. The client also passes with Cargo and rustc.
- [ ] Complete the remaining runtime audit. Unix-domain/non-Unix networking
  stubs, I/O API conformance, panic recovery and the wider platform matrix
  remain open. HTTP without TLS is not validation of HTTPS or async runtimes.

Latest evidence: [native upstream std](docs/upstream-std-2026-11-10.md).
Earlier evidence: [standard library and networking](docs/std-networking-2026-11-10.md).
Earlier evidence: [indirect assignment cleanup](docs/indirect-cleanup-2026-11-06.md).
Earlier evidence: [partial enum cleanup](docs/enum-cleanup-2026-11-06.md),
[I/O correctness](docs/io-correctness-2026-11-06.md),
[thread runtime](docs/thread-runtime-2026-11-06.md),
[ownership stability](docs/ownership-stability-2026-11-06.md),
[runtime correctness](docs/runtime-correctness-2026-11-06.md) and
[release follow-up](docs/release-readiness-2026-11-06.md).

## Upstream build checkpoints

These checks use the Apple Silicon host. Keep each upstream revision and the
toolchain used for host build scripts and proc macros with the results.

- [x] Run selected integration tests from Rust 1.98.1's own standard-library
  sources against the prepared upstream sysroot. The
  [upstream std test gate](tools/upstream_std_tests.py) compares test names and
  outcomes with rustc. The initial gate passes 96 tests with one ignored in
  the harness, number, error, path, thread and time suites.
- [x] Prepare checked std source interfaces for Rust 1.101.0-beta.1 and
  Bun's pinned Rust 1.102.0-nightly. The beta passes the 40-variant upstream
  smoke gate. The nightly matches rustc on the same 96 standard-library
  tests and one ignored test as Rust 1.98.1.
- [x] Preserve metadata through nested unsized tails. The upstream path
  suite now exercises `Box<Path>`, `Rc<Path>`, `Arc<Path>` and
  `CloneToUninit` without corrupting the call frame. The native DST fixture
  checks slice lengths and vtable size and alignment.
- [ ] Build and run rustc. Igel's locked `-p rustc-main` probe at Rust
  `5ec8cf47b045e3edffe3b65a1df6f3271c15833f` disagrees with the upstream
  lockfile. The scratch checkout reaches URC compilation with its pinned
  `beta-2026-11-10` host compiler and a matching prepared std source sysroot.
  Textual macro shadowing, the `AllocatorClone` import and the opaque
  iterator alias in the `rustc_data_structures` constructor are resolved.
  With `CFG_RELEASE` set, the build gets past `object`, `unic-langid-macros`
  and `rustc_apfloat` after fixes to enum discriminant casts, derive input
  and shift inference. Subsequent probes get past `gimli` with associated
  type default inference, `wasm-encoder` with sysroot prelude resolution,
  `bstr` with corrected `include_bytes!` reference depth, and `rustc_ast`
  with implicit `Box` patterns. Bounded const evaluation of byte-slice
  matches and loops gets past `objc2`'s const-generic method family
  selection. Igel now recognizes the legacy `proc_macro` manifest key.
  URC preserves both expanded input to block-local derives and the defining
  crate of a generated helper's `$crate` references. A standalone Igel build
  using `unic-langid` 0.9.6 now compiles and prints `en-US`. The incremental
  rustc build gets past `rustc_errors` and reaches `rustc_type_ir` and
  `rustc_target`. A standalone Igel build using `derive-where` 1.7.0 now
  runs after fixes for absolute attribute paths and derive helper attributes.
  Regression programs also verify named enum field defaults and declarative
  derive rules at both optimization levels. The subsequent rustc build
  reaches `rustc_hir` and `rustc_next_trait_solver`. A standalone reduction
  of the `rustc_type_ir` diagnostics now verifies method lookup and
  associated-type equality inherited through supertraits. The retry
  compiles `rustc_type_ir`. On the same revision, Igel now also builds
  `rustc_parse` after resolving projected closure parameter types before
  checking the body, and `rustc_next_trait_solver` after normalizing
  associated-type defaults during call checking. The full `rustc-main`
  retry reported one compiler error in `rustc_hir`: the
  `std::iter::iter!` builtin needs generator support. A standalone
  iterator that yields from a loop reproduces the failure with the matched
  beta sysroot. The upstream use in `rustc_hir::UseTree::resolutions`
  captures a borrowed tree and suspends in nested loops over recursive
  child iterators. Compiler bootstrap and a clean, locked build remain open.
- [ ] Build and run Bun. At `c87f97d40a931ea35fed57f179d59013a3537087`,
  Bun's build script fetched its pinned Rust path dependencies and ran
  code generation with its WebKit inputs. The Igel probe uses the
  `bun_executable` Rust library package with host nightly `2026-11-14` and
  a matching prepared std source sysroot. Igel now discovers implicit
  workspace path members such as `bun_css_derive`. URC now preserves a
  forwarded macro path as one fragment, which gets past `konst_macro_rules`.
  Ignoring doc comments in macro matchers gets past `konst`. The retry
  compiles `bun_malloc` after fixes to C callback coercions and wrapper
  sizes in array patterns. Explicit generic const calls now resolve the
  byte-array sizes in `bun_pod`. Proven transmutations among primitive
  values and byte arrays cut the reported trait errors from 54 to 20.
  Early layout evaluation now resolves the byte-array lengths for all
  20 reported ABI-struct cases on Apple Silicon, including
  `sockaddr_storage` with transparent `MaybeUninit` fields. Proving
  that padding-free C structs can be read as bytes drops the retry to
  17 errors. Evaluating the caller's safety assumption and checking
  destination bit validity now lets Igel build `bun_pod` with URC.
  The broader build gets past `derive_more`, `bun_alloc`, `bun_hpack`,
  and `bun_highway` after fixes for macro-generated imports, nested
  slice receivers, and static access. Fixes for borrowed integer shifts
  allow the separate `bun_webp` package build to finish. The next
  retry resolves `bun_core`'s cyclic public re-export and proves its
  transparent half-float wrapper can be read as bytes. Crate-level
  configuration excludes Bun's bundled ICU implementation on macOS.
  With `BUN_CODEGEN_DIR` pointing to Bun's generated files, the full
  package build gets past `bun_ptr` with `#[derive(CoercePointee)]` support
  for transparent wrappers with one `?Sized` type parameter. Evaluating
  named constant array lengths in derived field types lets `bun_dns_client`
  build. Host attribute macros now receive items with evaluated outer
  `cfg` attributes removed, matching rustc’s input for `bun_sys`.
  The next build reaches `bun_lsquic_sys`, `bun_sql`, and `bun_spawn_sys`.
  Safe C-ABI function items and pointers now pass the callback trait
  check used by `bun_lsquic_sys`. The full package retry passes
  `bun_sql` with edition-aware never fallback for a discarded `Result`
  and `bun_spawn_sys` with a `WinRusage` zero-initialization proof.
  The zero-initialization proof covers default-layout
  structs where field reordering cannot change their size or alignment.
  The next retry passes `bun_sema_parser` after evaluating lengths
  through aliases of borrowed constant array literals. Tracking pending
  globs during named imports fixes missing values in `bun_lint`.
  Updating downstream globs when their source binding changes fixes
  stale type imports in `bun_sema`, reducing its diagnostics from 1,296
  to eight. The subsequent build passes `bun_sema` after resolving
  restricted field visibility and evaluating constant unit-enum array
  lengths. The full build also reports smart-pointer method lookup
  failures in `bun_spawn` and `bun_http`. A separate `bun_format` build
  passes after allowing a later `?` expression to widen an inferred
  array element type from an array reference to a slice.
  Custom receiver lookup now searches the pointer's dereference targets
  for methods while passing the pointer itself to the call. The build
  proceeds past `bun_spawn` and `bun_http`. A standalone regression
  exercises virtual calls through a validated transparent pointer
  wrapper. Caching host toolchain
  discovery per producer directory lowers the number of `rustc --print
  sysroot` invocations from 61 to one in a 60-expansion macro probe.
  Early const evaluation now handles closed struct-valued constants
  and constructor calls in the array bound used by `bun_resolver`.
  Closed inherent associated types resolve through enum variant paths,
  as used by `bun_bundler`. Fieldless integer-repr enum fields can now
  contribute initialized bytes to a layout proof, as required by
  `bun_standalone_graph`. The rebuild gets through all three packages.
  Checking for a declared zero discriminant also resolves the
  `CompileOptions` zero-initialization proof in `bun_aot`. Applying
  the callback's expected signature to explicit `&mut [_]` annotations
  clears the remaining closure inference error. The full rebuild now
  stops in `bun_install` on transmutability proofs for `PackageVersion`
  and `NpmPackage`.
  The full native link and build timings remain open.
- [ ] Run the broader upstream std test suites, including cases with dev
  dependencies and in-tree library tests. The upstream test adapter
  records abort-mode panics through a child-local panic hook. An expanded
  Rust 1.98.1 probe matched rustc on 14 additional tests, including the
  panic, volatile fat-pointer and unsized `type_name` tests. A test-only
  Cargo package copied `create_dir_all_bare`, `env`, `env_modify`,
  `process_spawning`, `switch-stdout` and their shared `common` module
  from the same std source tree. With `rand` 0.9.5 (alloc only) and
  `rand_xorshift` 0.4.0, both stock Cargo and
  `igl test --compiler urc --no-doc --no-fail-fast --test-threads 1`
  passed 18 tests with one ignored. The URC run used the prepared std
  sysroot and abort-mode panics. The standalone std runner now also accepts
  `--program` for files with their own `main`. On Apple Silicon with Rust
  1.98.1, `ambiguous-hash_map` and `pipe_subprocess` match rustc's output
  and exit status. The selected harness suites match on 110 passing tests
  and one ignored test. Tests that replace the hook or require panic
  recovery still need coverage and runtime support.
- [ ] Compile a pinned snapshot of the top 100 crates.io crates after the
  upstream build and std gates. Record the ranking metric and snapshot date,
  package versions, feature sets, target, toolchain and per-crate outcomes.

## Release blockers, in priority order

| Priority | Work | Completion gate |
| --- | --- | --- |
| P0 | Wrong code, memory safety and runtime stubs | Differential executable tests cover the fix at O0/O2; no invented success values for unsupported operations. Audit bundled std modules and classify each API as implemented, explicitly unsupported or unimplemented. |
| P0 | Borrow checking, lifetimes and aliasing | Accept valid programs and reject invalid programs across an explicitly versioned rustc comparison corpus, including NLL, reborrows, variance, move paths and drop checking. Current type checking is insufficient. |
| P0 | Panic and cleanup semantics | Complete abort-mode coverage for destructors, callbacks, threads and tests. Expand source-location comparisons for complex expansions and additional platforms. Native unwinding, teardown during unwinding and panic recovery remain open. |
| P0 | Standard library compatibility | Extend the configured upstream source sysroot and native workloads to the complete std test suite and each claimed target; close native TLS, panic and remaining intrinsic/const gaps. Current macOS abort-mode execution does not meet the complete gate. |
| P1 | Language completeness | Expand coverage for trait solving, higher-ranked bounds, generic associated types, generic opaque aliases, coercions, const generics/evaluation, async closures, generators and all supported editions. Track minimized failures individually. |
| P1 | ABI and platform correctness | Rust/C aggregate returns, varargs, unwinding boundaries, SIMD, atomics, TLS, alignment, relocations and dynamic libraries pass execution tests on each advertised target. Cross-linking alone does not count as execution. |
| P1 | Real ecosystem workloads | Build and execute representative CLI, serde/derive, regex, networking, async runtime, database, FFI and large-workspace projects, including their test suites. Record versions, features, commands and failures. |
| P1 | Diagnostics and failure containment | Unsupported features produce actionable errors with spans; malformed/adversarial input cannot silently miscompile, hang indefinitely or emit a successful artifact after failure. |
| P1 | Distribution and reproducibility | Installed compiler works outside this checkout with a versioned bundled sysroot/runtime, deterministic artifacts, tested upgrades and explicit compatibility policy. |
| P2 | Compilation performance | Profile resolution and large-crate emission; use paired clean/edit/no-op measurements. Keep correctness gates enabled and report regressions. |
| P2 | Generated-code performance and tooling | Benchmark runtime performance, debug information/debuggers, profiling, coverage and developer tooling against stated release targets. |

## Milestones

1. **Reliable native CLI subset** — close executable/runtime regressions and
   publish an accurate support matrix with real command tests. In progress.
2. **Language and safety conformance** — grow a versioned differential corpus,
   implement borrow/drop checking and close silent wrong-code classes. Open.
3. **Native standard library and ecosystem** — execute standard-library and
   representative external-project suites on each target. Open.
4. **Release candidate** — repeatable CI on supported hosts, no known P0
   blockers, independently reproducible package, documented supported Rust
   version/features, measured compile/runtime performance. Open.
5. **Broader rustc parity** — continually expand the language, library and
   platform matrix. “All sorts of Rust” is the ongoing compatibility target,
   not a claim established by a small fixture suite.

## How to validate progress

```sh
# Run from the Igel repository root, with rust-src and locked dependencies installed.
cargo test --offline --manifest-path urc/Cargo.toml --workspace --all-targets
cargo test --offline -p igel-cli --test urc_native
python3 urc/tools/network_smoke.py --igl target/debug/igl --offline \
  --report .igel/network-release-gates.json
cargo build --offline -p igel-cli --release
target/release/igl build --compiler urc --offline --locked --rebuild-all \
  --target-dir .igel/release-validation
python3 urc/tools/release_smoke.py \
  --igl .igel/release-validation/debug/igl \
  --report .igel/native-cli-release-gates.json
```

Run bounded executable tests after linking, including pseudo-terminal and
redirected I/O, environment/error paths, subprocesses, concurrency and actual
command outputs. Save minimized reproductions and logs with compiler hashes,
target, optimization and dependency versions. Compare against rustc for
specified behavior; avoid asserting unspecified layout or NaN payloads.

Performance reports must distinguish frontend time, native emission, linking,
whole-command time and cache hits. The latest float-correctness pass measured
24.29 s before and 24.96 s after for clean workspace medians; it did not show
a speed gain. Larger historical speedups apply to their documented workloads,
not every Rust project or release-optimized runtime performance.
