#![forbid(unsafe_code)]
//! What a checked file looks like, for people and for the harness. Nothing
//! here is trusted: it only shows what the walk through the file found.
mod highlight;
pub mod inspection;
mod misspelt;
mod record;
mod report;

use caffeine_language::{MAX_SOURCE_BYTES as MAX, fail};
use caffeine_proofs::program;
pub use highlight::tokens_json;

/// Maximum UTF-8 input length for one file.
pub const MAX_SOURCE_BYTES: usize = MAX;

/// The replay record of a complete source, or why there is none.
pub fn record_source(source: &str) -> std::result::Result<String, String> {
    let mut program = program::Program::default();
    match program.run(source) {
        Ok(()) => View(&program).record(source),
        Err(error) => Err(error.message),
    }
}

/// Check the complete source and inspect the incoming state at a UTF-8
/// byte offset. All reply spans are half-open ranges in the submitted text.
pub fn check_source(source: &str, offset: usize) -> String {
    let mut program = program::Program::default();
    let mut repair = Ok(None);
    let result = if source.is_char_boundary(offset) {
        program.walk(source, &mut |program, error| {
            repair = View(program).repair(source, error);
        })
    } else {
        fail(
            "invalid",
            0..0,
            "Cursor is outside the source or splits a UTF-8 character",
        )
    };
    View(&program)
        .report(source, offset, result.err(), repair)
        .to_string()
}

/// A finished walk through a file, looked at from outside.
struct View<'p, 'a>(&'p program::Program<'a>);

impl<'a> std::ops::Deref for View<'_, 'a> {
    type Target = program::Program<'a>;

    fn deref(&self) -> &Self::Target {
        self.0
    }
}
