//! The bottom of urc: source files and the spans that point into them, interned symbols, and
//! diagnostics.
//!
//! Everything here is global and thread-safe, because every later stage runs in parallel:
//! files are parsed on all cores, bodies are type-checked and compiled on all cores, and they
//! all share one source map and one symbol table.

pub mod cache;
mod diagnostic;
mod edition;
pub mod hygiene;
pub mod image;
pub mod session;
mod source_map;
mod symbol;
pub mod sync;
pub mod target;

pub use diagnostic::{Diag, DiagCtxt, Label, Level, muted, render_human};
pub use edition::Edition;
pub use source_map::{
    FileId, Loc, SourceFile, SourceMap, Span, SyntaxContext, normalize_source, read_source,
    set_stdin, source_map,
};
pub use symbol::{Ident, Symbol, kw, sym};

/// Hash maps keyed by compiler-internal values (symbols, ids): FxHash, which is several times
/// faster than SipHash on small keys and needs no protection against adversarial input here.
pub type FxHashMap<K, V> = hashbrown::HashMap<K, V, rustc_hash::FxBuildHasher>;
pub type FxHashSet<K> = hashbrown::HashSet<K, rustc_hash::FxBuildHasher>;
pub use rustc_hash::FxBuildHasher;

/// How many definitions a crate can add to the standard library's before their tables have to
/// move, which takes longer than compiling a small crate.
pub const ROOM: usize = 1 << 16;

/// This crate's tables of the whole process.
pub fn image_roots() -> [&'static dyn sync::Root; 3] {
    [&symbol::INTERNER, &source_map::MAP, &hygiene::DATA]
}
