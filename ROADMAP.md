# URC (Ultra Rust Compiler) release readiness

Updated 2026-12-29. **Status: experimental; not a rustc replacement for release
builds or safety checking.** The goal is broad Rust compatibility with fast
compilation. A supported program must execute correctly, not merely compile.

This is the maintained progress checklist. A checked item means the stated
scope has reproducible evidence; it does not imply complete language support.
There is no meaningful percentage of “all Rust” covered by the current tests.

Latest rename and compatibility validation: [URC report](../docs/urc-validation-2026-12-10.md).
The upstream-std, panic-abort native host passes the bounded compiler-host smoke gate.

## Current priority

Correctness and stability come first, checked by compiling real projects (rustc,
Bun, the most used crates) and running their tests with both compilers. After
that comes compile speed, for small programs as much as for workspaces.

## Verified foundation

Checked on macOS arm64 against rustc 1.98.1 unless a line says otherwise.

- [x] Independent lexer, parser, macro expansion, name resolution, HIR, type
  inference, MIR, monomorphization, optimizer (hyprlift), native emission and
  built-in linker (hyprlnk). No LLVM.
- [x] The standard library is compiled from the toolchain's own `rust-src`
  (`library/`), not a copy. On macOS its checked form is kept as a memory image
  that later compilations map, so small programs don't pay for it again.
- [x] Panics unwind: `catch_unwind`, drops while unwinding, panics across
  threads and `should_panic` on macOS arm64. The bundled fallback std only aborts.
- [x] Proc macros and build scripts are compiled with URC and loaded in the
  compiler. `IGEL_URC_HOST=rustc` uses rustc for them; toolchains whose
  proc-macro bridge URC doesn't know (1.88) fall back to rustc by themselves.
- [x] Igel builds and tests a whole workspace in one compiler process
  (`IGEL_URC_BATCH=0` starts one per crate). A unit that doesn't compile is
  retried separately, and `--no-fail-fast` goes on with the others.
- [x] What build scripts ask of a compiler: `rustc -` (source from standard
  input), the toolchain's version, `E0658` for unstable library items and
  `E0554` for `#![feature]` on stable, `RUSTC_BOOTSTRAP`.
- [x] Futures have about the size rustc gives them: only what's live over an
  `.await` is kept, values that never exist together share space. Drop order of
  arguments, captures and partly moved arrays agrees with rustc.
- [x] Native AArch64 and x86-64 Mach-O emission; an x86-64 ELF backend exists.
  Execution on Linux and Windows is not established.
- [x] The suite (`python3 tools/run_tests.py`) runs every run-pass program at O0
  and O2 against output recorded from rustc. It passes in three modes: plain,
  `URC_BASE=1` (std compiled ahead, in-process) and `URC_IMAGE=wait` (from an image).

- [x] rustc's own UI tests (`tests/ui`), run with URC as they are with rustc: of
  the 8,003 that have to pass on this target, 7,995 do. Of the 12,824 that rustc
  has to refuse, URC refuses 8,604 and accepts about 4,180, many of them for
  lints, unstable features or messages it doesn't have. One overflows the stack.
- [x] Constants of concrete types are evaluated and checked where they are
  declared: a value that isn't one of its type, a panic, an overflow or a
  reference to what is gone is `E0080`, as is a constant that an instance needs.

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
- [x] Compile rustc's source (268 crates of `rustc-main`): no errors, 209 to 290 s. The
  resulting rustc runs and checks all of `core`.
- [ ] Use the self-built rustc for `alloc`, `std` and code generation.
- [x] Compile Bun's Rust source (231 crates of `bun_executable`, nightly-2026-11-14):
  no errors. 13 s in one process (196 units compiled, 35 from cache), 48 s with one
  process per crate.
- [ ] Link and run Bun: needs its C++ and WebKit parts, which weren't built here.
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
- [x] Lint: `igl lint` has 578 of the 1,087 lints of clippy and rustc, and reported
  nothing wrong on 58 crates that clippy didn't. After small edits clippy is faster:
  URC reads the sources of all dependencies again.
- [x] Compile the most used crates of crates.io together: 280 crates, no errors.
- [x] Run the examples in the documentation of `core`, `alloc` and `std`: 4,354 of 4,392
  pass. rustc refuses 23 of the others too (they aren't complete programs); most of the other
  15 use unstable features. Left out: `f16`, `f128`, coroutines and `type_info`.
- [ ] Run the crates' own test suites. See the list below.

Crates whose own test suites pass with URC exactly as with rustc 1.98.1, with the number of
tests (macOS arm64, debug, as of 2026-12-26; doctests aside): 105 crates, 26,319 tests.

idna 12664, typenum 1762, proptest 1520, pulldown-cmark 1177, derive_more 870, gimli 491,
crossbeam-channel 384, httparse 362, rayon 332, tokio-util 317, winnow 313, base64 303, globset
290, chrono 286, nom 268, num-integer 262, regex-automata 208, csv 183, textwrap 154, ignore
151, encoding_rs 151, aho-corasick 150, regex-syntax 149, serde_json 147, hyper-util 142,
zerocopy 142, hyper 133, darling 123, tokio-stream 118, heck 111, rayon-core 110, similar 107,
rand 104, flate2 97, pest 96, strsim 96, clap_builder 83, once_cell 75, anyhow 73, url 71,
quickcheck 69, num-traits 67, h2 66, smallvec 65, fixedbitset 65, tempfile 63, uuid 62, tracing
58, thiserror 55, bitflags 54, walkdir 49, bincode 46, postcard 46, ryu 46, reqwest 45, quote
41, crossbeam-epoch 40, indoc 39, humantime 38, crossbeam-deque 38, unicode-width 36, semver 34,
rustix 33, log 32, fastrand 32, miniz_oxide 29, subtle 28, mime 23, unicode-segmentation 23,
pin-project-lite 22, anstream 19, nix 19, tinyvec 19, env_logger 19, glob 18, zeroize 18,
percent-encoding 18, toml_edit 17, matchers 17, crc32fast 17, hex 16, object 15, memmap2 15,
sha2 14, unicode-normalization 13, sharded-slab 13, rand_chacha 13, hmac 11, socket2 11,
rand_core 11, itoa 11, getrandom 9, lazy_static 9, scopeguard 8, toml 8, regex 7, rustc-hash 7,
adler2 6, unicode-ident 5, bumpalo 5, http-body 4, sha1 3, md-5 2, ppv-lite86 2, futures-channel
1.

Also equal, without a count recorded: futures-util, memchr, itertools, hashbrown, bytes,
indexmap, http, crossbeam-utils, parking_lot, num-bigint, arrayvec, either, slab, byteorder.

Known differences: `ahash` 0.7.6 has a `no_panic` test that only links if
the compiler proves panics impossible (29 of 30 pass). The suites of `bstr`, `tower`, `syn` and `jiff` couldn't be run from
the published packages; that of `roaring` takes too long with both compilers.

## Release blockers, in priority order

| Priority | Work | Completion gate |
| --- | --- | --- |
| P0 | Wrong code, memory safety and runtime stubs | Differential executable tests cover the fix at O0/O2; no invented success values for unsupported operations. Audit bundled std modules and classify each API as implemented, explicitly unsupported or unimplemented. |
| P0 | Borrow checking, lifetimes and aliasing | Accept valid programs and reject invalid programs across an explicitly versioned rustc comparison corpus, including NLL, reborrows, variance, move paths and drop checking. Bodies are checked for moves, initialization, `mut` and conflicting borrows. A borrow is followed by the lifetimes in the types it gets to: through calls, fields, trait implementations, closures and `impl Trait`, until the last use or until a destructor could look at it. How lifetimes relate is checked against signatures (`lifetime may not live long enough`, `E0621`, `E0521`, `E0700`, and `E0309`/`E0310` for type parameters), and those have to be declared or clear (`E0106`, `E0261`, `E0637`, `E0726`). With a nightly toolchain each way through a body counts for itself, as rustc does there. Lifetimes written in bodies count too: on variables, casts, struct expressions, callees, closures and statics. Open, and accepted although rustc refuses it: lifetimes written in patterns and paths of associated constants, moves in match guards, those in trait objects and trait arguments of bounds, `T: 'a` in closures and behind `impl Trait`, borrows that go through function pointers, `dyn Fn` and generic callees, and lifetimes in async bodies. Checked since December 2026: borrows of single elements and ranges, what destructors and panics still look at, moves out of unions, `a @ pattern`, and closures that let what they own or borrow escape. Refused although rustc accepts it: associated types that are `'static` by a `for<'a>` bound, and bounds that only follow from the bounds of a field's type. |
| P0 | Panic and cleanup semantics | Unwinding works on macOS arm64. Open: x86-64 and ELF unwinding at runtime, the return value when a local's destructor panics (leaked). |
| P0 | Standard library compatibility | Extend the native workloads to the complete std test suite and each claimed target; close remaining intrinsic/const gaps. |
| P1 | Language completeness | Expand coverage for trait solving, higher-ranked bounds, generic associated types, generic opaque aliases, coercions, const generics/evaluation and all supported editions. Known gaps: `gen fn`, `async Fn()` bounds, `f16`/`f128`, 16-byte atomics, `const` arguments that are structs or strings, function pointers in constant evaluation, gating of unstable syntax, lints that deny by default. |
| P1 | ABI and platform correctness | Rust/C aggregate returns, varargs, unwinding boundaries, SIMD, atomics, TLS, alignment, relocations and dynamic libraries pass execution tests on each advertised target. Cross-linking alone does not count as execution. |
| P1 | Real ecosystem workloads | Build and execute representative CLI, serde/derive, regex, networking, async runtime, database, FFI and large-workspace projects, including their test suites. Record versions, features, commands and failures. |
| P1 | Diagnostics and failure containment | Unsupported features produce actionable errors with spans; malformed/adversarial input cannot silently miscompile, hang indefinitely or emit a successful artifact after failure. |
| P1 | Distribution and reproducibility | Installed compiler works outside this checkout with a versioned bundled sysroot/runtime, deterministic artifacts, tested upgrades and explicit compatibility policy. |
| P2 | Compilation performance | Single files, small libraries and a clean build of a medium application (48 crates: clap, serde, regex, tokio) compile faster than with rustc (hello world 32 against 64 ms, the application 3.1 against 5.0 s). `check` and a rebuild after an edit are about even with it (0.18 against 0.20 s, 0.43 against 0.44 s) once there is an image of the dependencies, a few seconds after the second build, and take two to three times as long before. Compilers in a build take over cores that others leave free. Open: what's left of imports and macro expansion with dependencies in an image, programs that emit their dependencies' code again although a dynamic library has it (`rustc-main`), memory of very large programs (9 GB for rustc), the first compilation before there is an image. Use paired clean/edit/no-op measurements. Keep correctness gates enabled and report regressions. |
| P2 | Generated-code performance and tooling | On arm64, vectors live in registers and the 3,680 stable functions of `std::arch::aarch64` give what they give with rustc. Unoptimized programs run at 0.1 to 1.1 times rustc's time in small kernels (`rt.py`). Optimized ones take 1 to 3.5 times as long as LLVM's, and 10 times where it vectorizes a loop. Benchmark runtime performance, debug information/debuggers, profiling, coverage and developer tooling against stated release targets. |

## Milestones

1. **Reliable native CLI subset** — close executable/runtime regressions and
   publish an accurate support matrix with real command tests. In progress.
2. **Language and safety conformance** — grow a versioned differential corpus,
   implement borrow/drop checking and close silent wrong-code classes. In progress:
   moves, borrows, destructors, lifetimes, matches, impls, bounds of types and
   constants are checked; what is open is in the table above.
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
