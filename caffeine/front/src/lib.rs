#![forbid(unsafe_code)]

mod edit;
mod lexer;
mod parser;

pub use caffeine_kernel::syntax::{Decl, Error};
pub use edit::{fill, scaffold};

/// Parses Caffeine declarations and proofs from source.
/// The kernel validates the parsed terms, formulas and proof steps.
pub fn parse(input: &str) -> Result<Vec<Decl>, Error> {
    parser::parse(input)
}

pub mod v1;
