#![forbid(unsafe_code)]

mod check;
mod clause;
#[allow(dead_code)]
mod core;
mod highlight;
pub mod inspection;
mod key;
mod lex;
mod offers;
mod program;
mod read;
mod replace;
mod replay;
mod report;
mod syntax;
mod wide;

pub use highlight::tokens_json;

use std::ops::Range;
/// Maximum UTF-8 input length for one Steps document.
pub const MAX_SOURCE_BYTES: usize = 65536;

type Span = Range<usize>;
type Result<T> = std::result::Result<T, Diagnostic>;

struct Diagnostic {
    status: &'static str,
    message: String,
    span: Span,
}

fn fail<T>(status: &'static str, span: Span, message: impl Into<String>) -> Result<T> {
    Err(Diagnostic {
        status,
        message: message.into(),
        span,
    })
}

/// Check the complete source and inspect the incoming state at a UTF-8
/// byte offset. All reply spans are half-open ranges in the submitted text.
pub fn check_source(source: &str, offset: usize) -> String {
    let mut program = program::Program::default();
    let result = if source.is_char_boundary(offset) {
        program.run(source)
    } else {
        fail(
            "invalid",
            0..0,
            "Cursor is outside the source or splits a UTF-8 character",
        )
    };
    program.report(source, offset, result.err()).to_string()
}
