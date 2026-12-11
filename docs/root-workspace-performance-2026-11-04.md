# Actual Igel root build, 2026-11-04

The real workspace now builds with `igl b --compiler urc`. A matched pair of
successful forced rebuilds took **73.95 s with per-crate compilation and 33.44 s
with the shared frontend**: 2.21× faster, or 54.8% less wall time. Both compiled
220 units with zero cache hits. Those benchmark-snapshot executables failed
runtime smoke checks. Subsequent [runtime and progress work](native-runtime-and-progress-2026-11-04.md)
fixes startup and native linking; full native Igel self-hosting remains unfinished.
The timings below describe the earlier snapshot, before that runtime work.

## Exact command requested

All commands ran in `/Users/byjonas/Documents/GitHub/rune`, using the normal Igel
home cache. `igl` resolved to `target/debug/igl`, the rustc-built development host
with embedded urc. It was not replaced with its native self-build output.
`/usr/bin/time -p` measured the entire command, including startup and planning.

| Command/sample | Compiled | Cached | Wall time | Exit |
|---|---:|---:|---:|---:|
| Saved original compiler: `igl b --compiler urc` | incomplete | incomplete | 77.09 s | 1 |
| Updated compiler: `igl b --compiler urc` | 220 | 0 | 38.90 s | 0 |
| Immediate repeat 1 | 0 | 220 | 0.15 s | 0 |
| Immediate repeat 2 | 0 | 220 | 0.10 s | 0 |
| Immediate repeat 3 | 0 | 220 | 0.10 s | 0 |
| After editing the reports/documentation | 2 | 218 | 16.65 s | 0 |

The original compiler failed at the arm64 branch-range limit while linking
`igl`. A further original-compiler attempt with timing enabled failed after
22.84 s with dependencies cached. Neither failure is a completed-build baseline.
The cached median above is 0.10 s; Igel's shorter reported execution times exclude
startup and planning.

Package fingerprinting conservatively invalidated `urc` and `igl` after those
documentation edits. That two-unit rebuild spent 16.2 s in the shared workspace
stage, including regeneration of the large executable. The cached samples
measure unchanged builds; they do not represent source-edit compilation times.

## Matched forced rebuilds

The same updated compiler ran these sequentially, with no other tests or builds
launched by this session running concurrently:

```sh
cd /Users/byjonas/Documents/GitHub/rune
IGEL_URC_BATCH=0 /usr/bin/time -p igl b --compiler urc --rebuild-all --timings
/usr/bin/time -p igl b --compiler urc --rebuild-all --timings
```

| Frontend | Compiled | Cached | Igel execution | Entire command | Exit |
|---|---:|---:|---:|---:|---:|
| Per crate | 220 | 0 | 73.91 s | 73.95 s | 0 |
| Shared | 220 | 0 | 33.35 s | 33.44 s | 0 |

This is one pair, in that order, without confidence intervals. Source, SDK and OS
caches were warm. `--rebuild-all` disables artifact restoration. Host build
scripts and procedural macros still use rustc. There is no new Cargo comparison.
These results do not support millisecond compilation of arbitrary large crates.

The shared workspace stage took 22.88 s. Its frontend resolved/expanded 203,234
definitions in 5.12 s, lowered HIR in 0.36 s and type-checked in 3.19 s. Native
emission for the three executables took 0.40, 3.08 and 6.87 s; linking took 0.13,
1.00 and 2.20 s. These phase measurements are distinct from end-to-end latency.

## Changes responsible

- Batch eligibility evaluates leading crate attributes and Cargo feature
  conditions. libc's inactive `cfg_attr(feature = "rustc-dep-of-std", no_core)`
  previously disabled sharing for the entire repository. Actual or potentially
  active `no_core` roots retain the separate compilation path. Timing output
  explains compatibility fallbacks.
- Multiple producers may share a physical source file. Source-context selection
  also matches the interface identity, and parse-cache keys retain logical file
  paths. Crate names, features and package environments remain producer-specific.
- Host procedural-macro placeholders have no target runtime dependency closure.
  They no longer make consumers see every sibling binary's global allocator,
  native library or exported root.
- Large arm64 objects extend calls through function-local veneers. Exported Rust
  runtime functions sit near appended C objects, keeping the C-to-Rust calls in
  this workspace within branch range. Small images retain direct calls. This
  fixes the observed root link failure; it is not a general linker-island
  implementation for arbitrarily large foreign object layouts.

## Validation and remaining limits

Passed: 53 compiler regressions, one compiler batch test, four sysroot tests,
eleven native ABI/runtime tests, two call-veneer tests, 37 scheduler tests and ten
Igel native integration tests. Integration coverage includes duplicate-source
producers with distinct features/environments, two custom allocators alongside
the default allocator with a shared host-macro dependency, and failed-link cache
isolation. The veneer execution test checks local/imported calls and returns.
Whitespace checks pass in both repositories.

At this benchmark snapshot, runtime smoke checks of the generated outputs failed:
`igl --version` and `hyprlnk --version` receive SIGSEGV; `igel-bench --version`
receives SIGTRAP. Runtime failures were also observed before this work. The
compiler does not yet implement Rust's complete borrow/lifetime checking or all
upstream std features. This report establishes build latency and link completion,
with those correctness limits explicitly remaining.

The benchmark host's SHA-256 is
`b3498e4546ccc8effbc40171de5f8ae84d8b14d48a43e9a5d5447107f6b68f6d`;
the saved original host's SHA-256 is
`ce8346307459916c7a0c920f1e541f3af97ddeac339dd76186bcd04bc8aee7e7`.
Machine-readable commands, exit statuses, versions, runtime checks and full logs
are retained locally in `.igel/root-build-performance/manifest.json` and its
sibling files at the repository root. The saved original executable is
`.igel/root-build-performance/igl-before`.
