//! Rust syntax for urc: tokens, the lexer, the syntax tree and the parser.

pub mod ast;
pub mod lexer;
pub mod parser;
pub mod token;
pub mod workers;

pub use lexer::{tokenize, tokenize_in};
pub use parser::{
    Edition, MAX_DEPTH, PARSER_STACK_SIZE, PErr, PResult, Parser, PathStyle, parse_file,
};

thread_local! {
    static PARSER_WORKER: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Start handler for Rayon pools configured with `PARSER_STACK_SIZE`.
pub fn parser_thread_start(_: usize) {
    PARSER_WORKER.set(true);
}

/// Whether this worker belongs to a pool with sufficient parser stack space.
pub fn on_parser_thread() -> bool {
    PARSER_WORKER.get()
}
