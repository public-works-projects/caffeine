//! A part of the submitted text, as the language's replies place things.

use std::ops::Range;

use serde::Deserialize;

/// The bytes `start..end` of the text.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Deserialize)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}

impl Span {
    pub fn range(self) -> Range<usize> {
        self.start..self.end
    }
}
