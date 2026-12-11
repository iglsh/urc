# Independent Rust compilation with hyprlift

The design target is milliseconds for small crates and small edits, and seconds
for representative workspace builds. These are targets, not achieved guarantees.
A crate containing expensive procedural macros, trait proofs or const programs
cannot have an unconditional millisecond bound. A successful check, an interface
publication and a working linked executable must be measured separately.

## Architecture decision

Use direct ahead-of-time native emission for build artifacts. It already exists
in this repository and produces executables without a VM, JIT startup or runtime
compiler. A JIT could reuse function fragments for a future interactive runner,
but does not remove parsing, macro expansion, type checking or safety checking.
There is no evidence here that adding a JIT makes executable builds faster.

URC owns Rust semantics and crate interfaces. Hyprlift owns bounded optimization
and the demand-driven native emission path, currently implemented by the new
`hyprlift` pass crate plus the existing `urc-codegen` instruction encoders.
Do not duplicate those encoders just to change the backend's name.

The current body representation can be reused: having places and control flow is
useful for ownership analysis, not a requirement to copy rustc's architecture.
The change is the scheduling unit and persistence boundary: a checked generic
body, a concrete function fragment and a crate interface, rather than repeated
whole-program collection and reconstruction of dependency source.

## What runs now

1. Parse, expand, resolve and type check using the existing frontend.
2. Seed the native queue with entry and explicitly exported functions.
3. Build one requested body's IR. Evaluate inline constants on its original IR
   before dead control flow can hide a compile-time failure.
4. Hyprlift threads empty jump chains, preserves jump cycles and compacts reachable
   blocks. At nonzero optimization levels it also propagates scalar copies within
   a block and folds known switches. The passes make a fixed number of linear
   traversals; there is no optimization fixed point or inlining explosion.
5. Emit native bytes. Calls, reified functions, closure adapters, const function
   pointers, static references, vtables and drops enqueue further requests.
6. Deduplicate instances across all frontiers. Evaluate requested static images
   and generate drop glue until all queues are empty, then write Mach-O/ELF.
7. Link an executable/cdylib, or index native object members in a static archive.

Generic cached IR remains unchanged during optimization. Scalar facts never cross
a block boundary and exclude any local whose address is taken anywhere in the
body. Moves remain explicit. Pointer arithmetic, memory accesses, arithmetic
overflow behavior, bounds assertions, destruction and assembly are not subject
to speculative rewrites. An optimization level currently selects the local tier;
`-O3` does not promise an LLVM-like optimizing pipeline.

`--urc-time` reports combined demanded IR/optimization/emission time, function
counts and block reductions. `--urc-dump=mir` uses the legacy eager traversal
for debugging and should not be used in timing comparisons.

## Shared native workspace builds

Compatible Igel builds now use `--urc-build-batch`: source interfaces are
published provisionally, then the changed target crates are expanded, resolved
and type checked in one compiler context. Std and dependency source are loaded
once for that graph. Requested executables, cdylibs and staticlibs are emitted
from the same typed context. This is an in-process workspace session, not a
persistent cross-invocation compiler service or a serialized checked interface.

Each producer retains its cfg, edition, source directory, generated inputs,
environment, features and dependency aliases. Entry points, exported roots,
native libraries and global allocators are selected from each output's actual
dependency closure. Internal symbols hash definition identities, preserving distinct
functions/statics when two versions of a crate share the same readable path. Linker/SDK environments travel with their individual jobs.
Unrelated binaries cannot resolve each other as undeclared dependencies. Cached
source-interface bytes are retained under the unit lock and materialized on disk
only when a shared compilation needs them; no-op builds avoid snapshot churn.

Native outputs stay in private staging until every required producer check and
native link succeeds. Igel then publishes artifacts and commits their CAS entries.
A later failed binary cannot leave an earlier staged binary as a successful build.
Unused invalid producer functions still fail the shared validation phase.

Wrapped compilers, sandboxed compiler jobs, mixed targets and potentially active
`no_core` roots retain the per-crate path. Inactive Cargo-feature `cfg_attr`
branches do not disable sharing. Repeated source roots retain separate producer
interfaces, cfgs, package environments and logical file paths. `IGEL_URC_BATCH=0`
selects it explicitly. Standalone `urc` invocation remains supported. Host
build scripts and procedural macros continue through the host toolchain.

HIR lowering uses a bounded number of parallel partitions to avoid shared-table
contention. Immutable hygiene marks/contexts have small thread-local caches;
ordinary source contexts bypass hygiene locks. Attribute-macro names are indexed
instead of scanning the complete macro table for every item attribute. Expanded
syntax is reclaimed alongside later stages when workers are available; a
single-worker compilation reclaims it immediately.

## Safety must precede optimization

An independent compiler must enforce ownership, initialization, move paths,
borrow conflicts, region outlives constraints, drop checking, pinning requirements,
trait coherence and unsafe-operation boundaries. Compilation speed cannot come
from accepting programs Rust rejects for memory safety. Rust documents why these
checks use control-flow analysis in its
[borrow checker guide](https://rustc-dev-guide.rust-lang.org/borrow_check.html).

The required future boundary is:

```text
resolved generic body + predicates + region constraints
       -> type / move / loan / drop checking
       -> CheckedBody + semantic dependency fingerprints
       -> instantiate / validate layout / hyprlift / native fragment
```

`CheckedBody` is a proposed capability, not an existing type or implemented safety
certificate. The current frontend erases lifetime information too early for this
boundary. Preserve it in semantic types and body operations first; then implement
the checker and explicit conditional cleanup. Only successful complete checks may
be cached as checked bodies. A source interface published for scheduling must
remain provisional until every required body has passed validation.

Optimizer proofs must preserve pointer provenance, alignment, initialization,
atomic ordering, externally visible panics and destruction. Layout and const
evaluation must agree with runtime code. Do not infer unrestricted `noalias` merely
from a reference type, remove checks without proofs, or equate an IR verifier with
borrow checking. Rust's [drop checking description](https://rustc-dev-guide.rust-lang.org/borrow-check/drop-check.html)
also makes clear that lifetime checking and drop elaboration are separate work.

## The next persistence boundaries

These are planned, not implemented by the initial native queue:

| Boundary | Persisted data | Invalidation inputs |
|---|---|---|
| Crate interface | Stable definition IDs, visibility, signatures, predicates, impl/coherence summaries, macros, checked generic templates, native-link requirements | Source/module set, edition, cfg, target, compiler/schema, generated inputs and macro expansion dependencies |
| Checked generic body | Typed control flow, move/loan/region facts, explicit cleanup and successful checking result | Body, referenced interfaces, trait environment, lint/safety policy and compiler/schema |
| Native function fragment | Instructions, symbolic relocations, unwind/debug sidecars, ABI/layout dependencies | Checked body, concrete arguments, resolved callees, target/features, layout/ABI version, panic/overflow/instrumentation flags and optimization tier |

Use stable IDs and content fingerprints; process-local interned type pointers or
definition indices are not persistent identities. A trait implementation change
can invalidate resolution even when a function signature stays unchanged. Inlined
callee bodies add body dependencies; a plain symbolic call adds ABI dependencies.
Macro environment access, generated files and build-script outputs belong in the
input manifest. Unknown dependencies disable reuse rather than producing stale
code. Publish cache entries atomically after success, and treat corruption as a
cache miss.

A persistent workspace session should retain immutable dependency interfaces,
interners and checked generic templates, backed by those artifacts. Explicit job
contexts carry each producer's cfg, edition, environment and dependency aliases;
mutating the process environment between parallel jobs is not valid isolation.
This session is the primary route to eliminating repeated std/dependency parsing.
It does not justify calling today's source-backed `.rmeta` a compiled interface.

## Compatibility and artifact contract

Keep Cargo-compatible command-line translation at the driver boundary. Internal
Rust libraries may use an independent, versioned capsule format once compiled
interfaces exist. Extensions alone do not provide compatibility. Current `.rlib`
and `.rmeta` outputs remain legacy urc interfaces; do not feed them to rustc.

Preserve documented Rust behavior and `repr` guarantees while choosing our own
internal ABI/layout where permitted. Native C interfaces, exported symbols,
relocations, TLS, archive indexes, shared-library rules, unwind tables and debug
information still have platform contracts. Each architecture/OS/object format is
an explicit implementation target. Rust dylibs, proc-macro targets, general TLS,
unwinding and other target combinations remain incomplete.

The existing host toolchain still builds procedural macros and build scripts.
Removing that dependency is separate compiler/bootstrap work. Stable Rust and
crate compatibility need a recorded conformance corpus, including compile-fail
tests; parsing the grammar or accepting std source is insufficient. Nightly
compiler-private APIs require a separately versioned compatibility policy.

## Delivery and measurement gates

1. **Implemented:** demand-driven native queue, initial local optimization tier,
   diagnostics before object publication, native static archive output and
   debug/release native regression coverage, and shared native workspace builds.
2. **Required for safety parity:** preserve regions; implement move/loan/drop
   checking and lexical cleanup; differential compile-fail and run-pass coverage.
3. **Required for millisecond dependency reuse:** serialized checked interfaces
   and bodies, stable IDs, persistent workspace sessions and native fragment cache.
4. **Required for competitive release runtime:** measured local register allocation,
   scalar folding with correct integer semantics, budgeted inlining and loop work.
   Increase optimization only with measured build and runtime benefits.
5. **Required for broad adoption:** standard library and real crate corpus,
   cross-target ABI/runtime checks, diagnostics, unwind/debug support, self-builds.

Measure cold source compilation, warm interface loading, edited-body compilation,
no-op reuse, object emission, linking and execution separately. Report hardware,
compiler build profile, source size and raw samples. Always run the produced
program; never count metadata publication or a cached artifact as a cold native
build. `bench/hyprlift.py` supplies a small reproducible baseline comparison, not
evidence of whole-workspace or all-crate speedups.
