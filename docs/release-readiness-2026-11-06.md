# Release-readiness follow-up, 2026-11-06

The maintained checklist is [ROADMAP.md](../ROADMAP.md). URC remains
experimental. This pass fixes observable native executable behavior and adds
a release gate that reports the remaining failures instead of treating a
successful link or `--version` invocation as release readiness.

## Missing terminal colors

The bundled standard library returned `false` from every `is_terminal` method.
Consequently `colored` disabled automatic colors even when native `igl` ran
in a terminal. Unix detection now calls `isatty` for the actual descriptor.
Standard streams and their locked handles, files, `OwnedFd` and `BorrowedFd`
are covered. Pipes, ordinary files and `/dev/null` remain non-terminals.

The generated-program test compares rustc and urc at O0/O2, with each standard
descriptor independently attached to a pseudo-terminal or redirected. The
third-party `colored` integration checks automatic colors, `NO_COLOR`,
`CLICOLOR=0`, `CLICOLOR_FORCE=1` and explicit overrides in debug/release builds,
with shared frontend batching enabled and disabled.

A full native Igel rebuild compiles 220 units with zero cache hits. Its output
now shows automatic colors under a pseudo-terminal, remains uncolored when
redirected and honors `--color=always`, `--color=never` and `NO_COLOR`.
The saved native executable from before this pass fails the automatic-color
check while the rustc-built host passes it.

## Subprocess callbacks

Unix `CommandExt::pre_exec` previously made `Command::spawn` return
`Unsupported`. Igel uses callbacks for process priority and jobserver
descriptor inheritance, so its native executable could not start compilation.

Registered callbacks now run in the forked child, in order, after descriptor
and directory setup and before exec. The runtime prepares paths and descriptors
before forking, uses a close-on-exec error pipe to report setup/callback/exec
failures, and reaps failed children. The post-fork runtime path avoids allocation;
callers retain Rust's unsafe, async-signal-safe callback obligation. Commands
without callbacks keep their existing `posix_spawn` path.

Rustc comparisons cover repeated spawning, callback order, execution in the
child, redirected stdout, environment delivery, PATH lookup, invalid cwd,
missing executables, callback errors (including an error with OS code zero)
and descriptor cleanup after repeated failures. `uid`, `gid` and `exec` API
parity remain unfinished. Process `Output` now has the expected comparison,
clone and debug traits; error-kind formatting no longer collapses every kind
to the same `io error` text. Custom error payloads remain unsupported.

## Expired constant storage and help crashes

Two promotion gaps allowed references to expire with a function's stack:

- Unit-enum tables returned as `&'static [Self]` were constructed on the stack.
- Implicit method receiver borrows such as `["true", "false"].iter()` also
  borrowed stack storage, including when their iterator escaped the function.

Eligible immutable values now live in the constant pool. Unit enum tags use
the same direct/niche encoding as MIR constant interpretation. Implicit
receiver promotion preserves subsequent unsizing adjustments, and evaluates
its allocation directly instead of recursively interpreting its own promoted
MIR operand. Mutable borrows, local values, user calls, Drop and Freeze gates
retain their existing restrictions. General Rust promotion remains incomplete.

Permanent regressions overwrite the old stack frame before inspecting enum
tables or using returned iterators. They cover signed discriminants, unit
structs, niche-encoded `None`, borrowed and boxed iterators and mutable local
arrays. Both new programs agree with rustc at O0/O2. The saved pre-fix enum
program reads 85 instead of 11; the implicit-receiver program reads an invalid
string length.

The implicit receiver bug affected Clap's boolean possible-values iterator,
causing native `igl help build` to read garbage strings and abort. A focused
probe using the actual locked Clap sources isolated it. A permanent Igel test
now renders help with bool, enum and float parsers in debug/release builds,
with batching enabled and disabled. The rebuilt native `igl help build`
completes both with a terminal and with redirected output.

## Release gate and open failures

Run the bounded executable gate against an actual generated binary:

```sh
python3 urc/tools/release_smoke.py \
  --igl /absolute/path/to/generated/igl \
  --report /path/to/release-smoke.json
```

The script uses a temporary two-package project, local dependencies and a
private Igel cache. It captures commands, status, output and deadlines in JSON.
Timeouts kill and reap the entire process group, including compiler children.
The script exits unsuccessfully if any gate fails.

| Gate | rustc-built Igel host | Native-built Igel |
| --- | --- | --- |
| Version, build help, project discovery, metadata, dependency tree | Pass (5 checks) | Pass (5 checks) |
| Embedded urc check, build, run and test of the small workspace | Pass (4 checks) | Exceed 15-second deadlines |

The native compile-command failures remain **open release blockers**. An
earlier check after only the callback fix also exceeded 90 seconds. A direct
bounded compiler probe reports `resolving`; a macOS CPU sample shows active
lexing/interning, TLS lookup overhead, and idle workers spinning in the bundled
condition variable. This is not proof of a deadlock. Investigate these hot paths
and the bundled collection implementations before making native compiler
self-hosting or compile-speed claims.

## Validation

- `cargo test --offline --manifest-path urc/Cargo.toml --workspace --all-targets`
  passes all 147 test functions. Its two run-pass drivers execute all 100 native
  programs at O0 and O2 (200 executions).
- The run includes 54 compile regressions, 39 compiler unit tests, 11 ABI tests,
  invalid-program comparisons against rustc, and terminal/pre-exec comparisons.
- All 17 Igel native integration tests pass, including real color and Clap
  dependencies, batching on/off, debug/release builds, cached builds and source
  changes. The dependency-cache fixture now includes enum tables and returned
  literal-array iterators in addition to precise floats.
- The configured upstream std metadata probe still passes.
- The final `cargo build -p igel-cli --release --offline` succeeds.
- Changed standalone Rust files pass rustfmt checks; diff whitespace checks and
  a strict C syntax/warnings check pass. The bundled root std source retains
  its existing formatting.

## Evidence

Local evidence lives under `.igel/release-readiness-2026-11-06/` at the Igel
workspace root. Key records include:

- `before-colors.json` and `ready-colors-and-help.json`;
- `promotion-comparison.json`, `enum-before.json` and the receiver reproduction;
- `release-compiler-tests.log` and `release-igel-tests.log`;
- `release-smoke-host.json` and `ready-smoke-native.json`;
- `native-compiler-triage.json`, its progress log and CPU sample;
- the generated native executable at `workspace-ready/debug/igl`.

This pass does not claim a compile-speed gain. Workspace rebuilds ran alongside
regression suites and are functional validation, not controlled benchmarks.
Full borrow/lifetime checking, native upstream std, panic unwinding, broader
ecosystem conformance and independently installable release packaging remain
open in the roadmap.
