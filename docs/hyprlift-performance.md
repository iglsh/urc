# Native hyprlift measurements, 2026-11-04

This records the initial backend change before shared native workspace builds.
See the subsequent [workspace measurements](native-workspace-performance.md) for
the 8–13× improvement from eliminating repeated dependency frontend work.

These measurements show an architectural foundation, not the requested large build-speed improvement. Total times are broadly similar, with small improvements and regressions. Std/dependency loading still dominates; this does not demonstrate millisecond std-using crates or seconds-long complete workspace builds.

Platform: `macOS-27.2-arm64-arm-64bit`, `arm64`. Both compiler binaries use the optimized development profile (`opt-level=3`). The baseline executable was saved from the existing working tree before these changes; the tree already contained substantial development work. This is not a comparison against upstream rustc.

Each row has one warmup and five measured samples per compiler, interleaved with alternating invocation order. Every sample starts a fresh compiler process and writes a fresh native artifact; filesystem and OS caches are warm. Linking rows include the system linker. Linked programs were executed and their stdout/stderr checked against the fixtures. Program execution is excluded from compilation timing. No other compiler tests from this session overlapped the comparison.

[Raw samples and binary hashes](../../bench/results/hyprlift-2026-11-04.json) are retained. There are no confidence intervals; small differences should not be treated as established speedups.

| Fixture | Opt | Output | Before median (ms) | After median (ms) | Change |
|---|---|---|---:|---:|---:|
| `control` | O0 | obj | 12.16 | 12.15 | -0.1% |
| `control` | O0 | link | 57.69 | 55.85 | -3.2% |
| `control` | O2 | obj | 12.82 | 12.87 | +0.3% |
| `control` | O2 | link | 59.23 | 58.76 | -0.8% |
| `drop_glue` | O0 | obj | 1126.79 | 1092.31 | -3.1% |
| `drop_glue` | O0 | link | 1152.90 | 1150.73 | -0.2% |
| `drop_glue` | O2 | obj | 1094.82 | 1115.89 | +1.9% |
| `drop_glue` | O2 | link | 1135.51 | 1166.89 | +2.8% |
| `async_compact` | O0 | obj | 1154.36 | 1103.99 | -4.4% |
| `async_compact` | O0 | link | 1158.41 | 1143.61 | -1.3% |
| `async_compact` | O2 | obj | 1117.02 | 1109.46 | -0.7% |
| `async_compact` | O2 | link | 1179.46 | 1144.14 | -3.0% |

The `control` fixture supplies a small `no_core` runtime. The other two fixtures load std/core interfaces and dependency bodies. All are small regression programs, not representative whole crates or application workspaces.

## Native work and object size

| Fixture | Opt | Eager MIR + codegen median (ms) | Demanded IR + hyprlift + codegen median (ms) | Object bytes before / after |
|---|---|---:|---:|---:|
| `control` | O0 | 0.70 | 0.67 | 12796 / 12572 |
| `control` | O2 | 0.76 | 0.72 | 12796 / 12556 |
| `drop_glue` | O0 | 1.54 | 1.54 | 10009 / 9649 |
| `drop_glue` | O2 | 1.47 | 1.57 | 10009 / 9617 |
| `async_compact` | O0 | 27.99 | 15.35 | 222355 / 220371 |
| `async_compact` | O2 | 28.02 | 15.76 | 216296 / 212860 |

These stages include different scheduling overhead and are rounded by the compiler. They are not optimizer-only timings. Native object sizes can improve without a comparable wall-time improvement.

## Validation

- All 80 run-pass fixtures compiled and ran at O0 and O2 (160 compile/run checks).
- Ten hyprlift unit tests and seven new driver/native-artifact tests passed.
- Existing compiler (49), cross-architecture native ABI (11), native dependency (3), workspace batch (1), host macro (1), channel (6) and stdio (1) test functions passed.
- All six Igel native/workspace integration tests passed, including building and executing a multi-crate workspace.
- `cargo check -p igel-cli` and whitespace checks passed.

This covers the current regression corpus. It does not establish Rust language completeness, full ownership/lifetime checking, production release optimization quality or support for every target. See the [architecture and remaining work](hyprlift.md).

## Reproduce

```sh
cargo build --manifest-path urc/Cargo.toml --bin urc
python3 bench/hyprlift.py --compiler urc/target/debug/urc \
  --before /path/to/saved/baseline --repeat 5 --output /tmp/hyprlift.json
```
