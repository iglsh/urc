# hyprlift: from checked MIR to machine code

`hyprlift` is URC's optimizer; `urc-codegen` decides what gets compiled, places
values in registers and writes the instructions. There is no LLVM, no JIT and no
whole-program IR: every step works on one body, in time close to linear in its size.

Ownership, borrows, lifetimes, matches and constants are checked before any of this
(see [architecture.md](architecture.md)), on MIR that nothing has changed yet.

## Steps

1. Compilation starts from the entry point and what is exported. Emitting a function
   asks for the functions, statics, vtables and drop glue it names, until nothing is
   left to do.
2. A body gets its concrete types and explicit drops. Its constants are evaluated
   before anything is removed, so an error in dead code is still one.
3. `urc-codegen/src/inline.rs` replaces calls of small functions by their bodies.
   Callees are finished first (Tarjan's algorithm), and functions that call each other
   in a circle stay calls, so the result doesn't depend on which function came first.
4. `hyprlift/src/simplify.rs` cleans up, before inlining and after it.
5. `hyprlift/src/rotate.rs` (optimized builds) puts the condition of a loop at its end,
   and `select.rs` turns a branch between two values into a conditional select.
6. `urc-codegen/src/homes.rs` gives registers to locals (AArch64).
7. The emitter writes instructions, and the driver Mach-O or ELF.

## The optimizer

Almost everything rests on locals whose address nothing takes: only the statements that
name them change them. There is no alias analysis beyond "two fields of the same pointer
are apart", and nothing is concluded from a reference being `&mut`. Rounds of these passes run until nothing changes, 4 at most
without optimization and 24 with it:

- **Propagation.** Copies, constants, casts, references and parts of aggregates are
  followed to where they come from, along the dominator tree. Optimized builds also
  reuse a computation that a dominating block has made, and what a branch has decided.
- **Blocks.** Known branches are folded, jumps to a decision that is known already go
  past it, and ways that the program promises not to take are dropped.
- **Aggregates.** Small structs, tuples and enums that are only used by their fields
  become one local per field.
- **Memory** (`memory.rs`, optimized builds). Within a block, what was last written to or
  read from behind a pointer is remembered until something else could have changed it.
  Integers put together from adjacent bytes are loaded at once.
- **Ranges.** Comparisons that a mask, a remainder or a widening cast decides, such as the
  bounds check of `table[x & 3]`, are folded.
- **Unused** computations and locals go away, and values are written right to where
  the next statement would copy them.
- `match a.cmp(&b)` becomes one comparison.

Never removed: calls that can do something, volatile and atomic accesses, drops, and
checks of bounds or overflow whose outcome isn't known.

## Registers

A local can live in a register, or two for a pair such as a slice, if its address is
never taken. Its *ranges* are the parts of the body where its value still matters.
Those used most, by loop depth, choose first; two locals share a register if their
ranges don't touch. A range with a call inside needs a register that calls preserve.
Values related by a copy prefer the same one, which makes the copy free.

Vectors of 8 and 16 bytes live in the floating-point registers. Calls only preserve the
lower half of those they do, so a vector of 16 bytes that outlives a call stays in the
frame. `urc-codegen/src/vector.rs` has the instructions for Rust's `simd_*` intrinsics and
`neon.rs` those for the functions of LLVM behind `core::arch::aarch64`. What neither of
them covers goes through the frame lane by lane.

Each block has a position of its own before its first statement: a value that arrives
there has to survive a call that comes first.

## Working on it

- `URC_DEBUG_LIFT=<part of a symbol>` prints the final body of a function and the
  registers of its locals. Add `URC_IMAGE=off` for functions of the standard library.
- `--urc-time` reports times, functions and blocks. `--urc-dump=mir` shows bodies as
  they are before any of this.
- A change is checked by the suite at O0 and O2, and by rustc's UI tests that have to
  pass, at both `-O0` and `-Copt-level=3`.

## What's missing

Moving computations out of loops, unrolling, vectorizing, and register allocation on
x86-64. The state against LLVM is in the [roadmap](../ROADMAP.md).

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
