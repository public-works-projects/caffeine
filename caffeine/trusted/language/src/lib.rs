#![forbid(unsafe_code)]
//! What words, names, kinds, terms and formulas are, and how a line of a
//! file is read.
pub mod check;
pub mod clause;
pub mod forms;
pub mod key;
pub mod lex;
pub mod read;
pub mod syntax;
pub mod types;

use std::ops::Range;
/// Maximum UTF-8 input length for one file.
pub const MAX_SOURCE_BYTES: usize = 65536;

/// PROVISIONAL: the name of the sort of whole numbers.
pub const WHOLE: &str = "Int";

pub type Span = Range<usize>;
pub type Result<T> = std::result::Result<T, Diagnostic>;

#[derive(Clone)]
pub struct Diagnostic {
    pub status: &'static str,
    pub message: String,
    pub span: Span,
}

pub fn fail<T>(status: &'static str, span: Span, message: impl Into<String>) -> Result<T> {
    Err(Diagnostic {
        status,
        message: message.into(),
        span,
    })
}
