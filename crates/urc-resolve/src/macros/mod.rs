//! Macros: `macro_rules!`/`macro` (the `mbe` engine) and the compiler's built-in macros.

pub mod builtin;
pub mod mbe;
pub mod print;

use std::sync::Arc;

/// How a macro expands.
#[derive(Clone)]
pub enum MacroImpl {
    Rules(Arc<mbe::MacroRules>),
    Builtin(builtin::BuiltinMacro),
    Procedural {
        library: std::path::PathBuf,
        name: String,
    },
    /// The definition didn't compile (the error was reported); calls expand to nothing.
    Broken,
}
