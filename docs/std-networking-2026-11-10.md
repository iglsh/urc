# Standard library and networking, 2026-11-10

Follow-up: [native upstream standard library](upstream-std-2026-11-10.md) fixes
the import/identity and native runtime blockers described below and adds an
opt-in upstream std sysroot. This report records the earlier bundled-runtime work.

The standard library is a real compatibility blocker, but parsing it is not the
main missing piece. URC consumes upstream `core` and `alloc` sources and uses
its own incomplete `std`. Its configured upstream std metadata probe passes on
this checkout. That probe does not establish complete native std compilation:
using its source interface in a small native program currently fails to import
`std_detect` feature-detection macros and `rustc_demangle` items.

The bundled networking implementation was a concrete wrong-behavior blocker.
`ToSocketAddrs` returned empty iterators for hostnames, TCP/UDP sockets had no
OS handle, and methods returned invented successful results. A minimal
`("localhost", 80).to_socket_addrs()` assertion reproduced the failure before
any external crate was involved.

## Implemented behavior

On Unix, `std::net` now uses owned socket descriptors and a platform adapter
compiled against the target's system headers. Rust and C exchange a fixed
address representation rather than assuming Linux and Darwin share socket
layouts, option numbers or errno values. Failed setup closes the descriptor;
errors retain the OS code. Linux creation/acceptance sets close-on-exec
atomically; Darwin configures close-on-exec and suppresses SIGPIPE for newly
created sockets. Linux sends suppress SIGPIPE per call.

The implemented surface includes:

- IPv4/IPv6 numeric addresses and system name resolution, string/tuple/slice
  `ToSocketAddrs` forms, and address fallback for bind/connect. UDP `send_to`
  uses the first resolved address, matching std.
- TCP connect, bounded connect, listen/accept/incoming, shared and owned
  Read/Write, peer/local addresses, peek, shutdown and nonblocking mode.
- UDP bind/connect, connected and addressed sends/receives, peek and empty
  datagrams.
- Cloning, OwnedFd/BorrowedFd/raw-descriptor transfer, automatic close,
  read/write timeouts, TCP_NODELAY, TTL, broadcast, multicast loop/TTL and
  multicast membership options. OS errors are preserved for unsupported
  combinations, such as IPv4 TTL operations on Darwin IPv6 sockets.

`LazyLock` was another missing std API required by `ureq`. It now publishes
initialization through Once, moves the initializer to the winning thread,
drops unused captured initializers and destroys initialized values. Its Sync
implementation requires Send for the initializer and Send + Sync for the
value. This implementation targets the existing aborting-panic runtime;
unwind recovery/poisoning is still outside that runtime's supported behavior.

The crate also needed `f32::log`/`f64::log`; these now use `ln(x) / ln(base)`,
as upstream std does. Float regressions include both precisions and invalid
logarithm domains.

## Reproducible executable gates

Run from the Igel repository root:

```sh
cargo test --offline --manifest-path urc/Cargo.toml --test network --test lazy_lock
cargo test --offline --manifest-path urc/Cargo.toml --workspace --all-targets
cargo build --offline -p igel-cli
cargo test --offline -p igel-cli --test urc_native
python3 urc/tools/network_smoke.py --igl target/debug/igl --offline \
  --report .igel/network-release-gates.json
```

The network differential test compiles and executes with both rustc and urc
at O0/O2 in Rust 2021/2024. It exercises IPv4/IPv6 loopback traffic, DNS,
fallback, actual error paths, timeouts, options, multicast membership and
descriptor lifetime. Each variant also exchanges data with a rustc-built host
peer. Child compiler and program processes have deadlines. The LazyLock
comparisons cover concurrent initialization, unused/initialized destruction,
non-Sync Send initializers, default/debug behavior and rejection of non-Send
initializers shared between threads.

The HTTP gate copies a locked fixture using **ureq 3.4.2**,
**ureq-proto 0.6.4**, **http 1.5.0** and **httparse 1.10.1**. Default ureq
features are disabled; this gate exercises HTTP without TLS or compression.
It rebuilds all dependencies and checks debug/release with batching on/off,
plus rustc debug/release controls. All six combinations pass on macOS arm64.
Each executable resolves localhost, follows a redirect, reads fixed-length
and chunked responses, sends a POST body and verifies the returned data. The
host records actual requests and checks their paths and body. Reports retain
commands, compiler hashes, host architecture, rustc version, exit status,
output, request records and the exact lockfile. macOS CI now runs the compiler
suite and HTTP gate and uploads the HTTP evidence as an artifact; the local
equivalent was validated here, while the hosted CI run remains to be executed.

The generated programs only contact loopback peers. Without `--offline`, the
build can fetch the locked crates. `--urc /absolute/path/to/urc` selects a
standalone compiler; otherwise the supplied Igel executable uses its embedded
compiler. This gate is not a native-built compiler-host test.

Validation on macOS arm64 passed the full compiler workspace/all-targets run
(156 test functions), both additional LazyLock tests, and all 19 Igel native
integration tests. The workspace run includes all 110 native programs at O0
and O2, both Apple architecture ABI/link checks, installed core/alloc and
bundled std source checks. New and changed standalone Rust files pass rustfmt;
the C adapter passes strict warnings/syntax checks for Apple arm64 and x86-64.
The Python gate and CI workflow pass syntax checks.

Local logs and before/after probes are under
`.igel/std-network-2026-11-10/` in the parent Igel checkout, including
`http-release-gate-final.json`, `upstream-std.json`, `upstream-native.log`, the
compiler suite log and the Igel integration log.

## Remaining release work

This establishes a working synchronous HTTP crate workload, not support for
most crates. Unix-domain sockets and non-Unix networking still have compatibility
stubs. DNS cancellation, unusual socket teardown, external raw-descriptor
behavior, broader multicast operation and Linux/Windows execution need further
coverage. TLS, async network runtimes and complete upstream std native tests
remain unverified. Full borrow/lifetime checking, panic unwinding, reliable
native compiler-host behavior and installable sysroot packaging remain separate
release blockers in the [roadmap](../ROADMAP.md).
