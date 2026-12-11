# Shared native workspace measurements, 2026-11-04

The [actual root workspace report](root-workspace-performance-2026-11-04.md)
records the subsequently fixed shared-frontend fallback and arm64 link failure:
successful forced root builds take 73.95 s per crate versus 33.44 s shared.
The subsequent [runtime/progress report](native-runtime-and-progress-2026-11-04.md)
records working tool startup and native C linking, with native Igel self-hosting
still incomplete. These timings and the synthetic measurements below retain
their original compiler snapshots and workload scope.

The 202-package native debug workload improved from **25.79 s to 1.99 s**
against the saved pre-change Igel/urc binaries, a **13.0× speedup**. Cargo/rustc
took **4.36 s** in the candidate comparison, making the new path **2.2× faster**
on this workload. Every build succeeded and both produced executables ran and
checked their results after every sample.

These are synthetic workspaces of small std-using crates. They measure dependency
and per-crate overhead, not compilation of arbitrary large crates, full Rust
compatibility, ownership/lifetime checking parity, or release runtime quality.

## Results

Times are medians in seconds. Cold means a fresh target directory and, for Igel,
`--rebuild-all`, which disables artifact restoration. Source, SDK and filesystem
caches are warm. Each experiment has three cold samples and five cached samples
per tool, with alternating invocation order. No compiler tests or other builds
launched by this session overlapped the recorded experiments.

| Workload | Previous Igel/urc | New Igel/urc | Cargo/rustc | Speedup over previous |
|---|---:|---:|---:|---:|
| 42 packages, debug, cold | 6.541 | 0.778 | 0.932 | 8.4× |
| 202 packages, debug, cold | 25.785 | 1.988 | 4.364 | 13.0× |
| 42 packages, release, cold | 6.560 | 0.788 | 0.939 | 8.3× |
| 42 packages, debug, cached | 0.069 | 0.070 | 0.081 | 1.0× |
| 202 packages, debug, cached | 0.137 | 0.151 | 0.367 | 0.9× |
| 42 packages, release, cached | 0.064 | 0.074 | 0.072 | 0.9× |

Cargo values above come from the candidate experiments. The separate baseline
experiments also ran Cargo: their cold medians were 0.824, 4.050 and 0.820 seconds
respectively. Small differences are subject to machine noise; there are no
confidence intervals. Cached builds have not improved against previous urc,
and the small cached release workload is slightly slower than Cargo.

The first candidate cold samples were 1.118, 3.089 and 1.088 seconds respectively;
they are included. The first candidate cached samples were 0.296, 0.882 and 0.284
seconds and are also included. The report does not discard startup outliers.

[All raw samples, commands, versions and executable results](../../bench/results/urc-native-workspace-2026-11-04/manifest.json)
are retained alongside build logs. Both compilers were built with their optimized
development profiles (`opt-level=3`) on `macOS-27.2-arm64-arm-64bit`.
Cargo/rustc are version 1.98.1. The baseline was saved from the existing dirty
development tree before this change, rather than from a clean historical commit.
Binary SHA-256 hashes are in the manifest; Igel uses its embedded urc driver.
Each experiment uses a private writable Igel cache. Program execution occurs after
the build timer stops. All 96 build commands and 192 executable checks passed.

## What changed

Previously, native compilation reloaded and reconstructed std and dependency
source separately for each producer. Compatible workspace builds now publish
provisional source interfaces, expand/resolve/type check the producers together,
and emit the requested native artifacts from one typed context. Dependency source
is loaded once for that graph. This shares work within an invocation; it does not
introduce a persistent daemon or a serialized AST cache.

HIR lowering uses a bounded number of parallel partitions. Hygiene lookups have
root-context fast paths and small thread-local caches. Attribute-macro lookup uses
an index. Expanded syntax can be reclaimed alongside later compilation stages.
Cached interfaces are retained as bytes under the unit lock and materialized only
when needed, avoiding filesystem snapshots for each cache hit on a no-op build.

The shared native path preserves each producer's flags, cfg, edition, environment,
dependency aliases and output roots. Entry points, allocators, native libraries
and exported roots follow each output's dependency closure. Definition identities
disambiguate internal symbols from multiple versions of a crate. Native artifacts
are staged privately and published only after all required checks and links pass.
See the [architecture and fallback conditions](hyprlift.md#shared-native-workspace-builds).

## Validation and limits

Eight Igel native integration tests and 36 scheduler unit tests pass, including
multi-binary linking/execution, a later failed link discarding earlier staged
outputs, undeclared dependency rejection, unused invalid producer rejection,
allocator isolation, `no_main`, cached interface isolation, and two versions of
one crate with identically named functions and statics.

Compiler validation also passed 49 compilation regressions, seven hyprlift driver
tests, three native dependency tests, one procedural macro test, one workspace
batch test, and six span/hygiene tests. The existing native corpus was exercised
at O0/O2, including 80 run-pass fixtures and eleven ABI/runtime tests.
Whitespace checks pass. Workspace-wide rustfmt checking still reports unrelated
existing formatting differences in coroutine/parser/channel code.

An actual `igl build --workspace --compiler urc --locked --rebuild-all`
self-build was also attempted with a private cache. After resolving/downloading
dependencies it failed on unresolved libc imports in dependencies, including the
host-compiled `jobserver` crate. The saved baseline fails on the same imports.
These failures do not count as speed wins; the [self-build logs and exit statuses](../../bench/results/urc-native-workspace-2026-11-04/self-build/candidate-result.json)
are retained alongside the synthetic comparisons.

This does not establish a working native self-build of the actual Igel workspace.
The compiler still lacks complete borrow/lifetime checking and language/runtime
coverage. Release uses hyprlift's current bounded local optimization tier; build
speed does not imply rustc/LLVM runtime optimization parity.

## Reproduce

```sh
cargo build --offline -p igel-cli
python3 bench/native_workspace.py /tmp/urc-native-202 --crates 200
python3 bench/compare_compilers.py --project /tmp/urc-native-202 \
  --mode build --cold-runs 3 --warm-runs 5 \
  --verify-bin first --verify-bin second
```

Use `--crates 40` for the 42-package workload. Add `--release` to the comparison
for the release profile. `--igl /path/to/saved/igl` selects a saved baseline.
`IGEL_URC_BATCH=0` selects per-crate native compilation in normal Igel use;
the comparison script exposes the same choice as `--urc-batch off`.
