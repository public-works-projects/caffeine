//! The focus: the proof, and within it the arm, that the cursor of the
//! source editor last used is in. Every view of one proof or one case shows
//! what belongs to it.
//!
//! The lookup is the one function `at`. It reads the worker's outline of
//! the text; a finer answer for the cursor from the language itself (a line
//! within a proof, with the facts in scope there) takes its place without
//! any view changing.

use std::ops::Range;

use serde::Deserialize;

#[derive(Clone, Debug, PartialEq, Deserialize)]
pub struct Focus {
    pub spec: String,
    /// The arms entered, outermost first; empty outside every arm.
    #[serde(default)]
    pub path: Vec<String>,
    /// Half-open, in zero-based UTF-8 bytes of the text it was found in.
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Deserialize)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}

/// The proofs of one text and their arms. Empty for a text that has none
/// or does not parse.
#[derive(Default, Deserialize)]
pub struct Outline {
    #[serde(default)]
    scopes: Vec<Focus>,
    #[serde(default)]
    status: String,
}

impl Outline {
    /// The worker's outline, when the text has one.
    pub fn parse(json: &str) -> Option<Self> {
        let outline: Self = serde_json::from_str(json).ok()?;
        (outline.status == "outline").then_some(outline)
    }
}

/// What a cursor at byte `offset` of the outlined text is in: the smallest
/// scope around it. `None` outside every proof.
pub fn at(outline: &Outline, offset: usize) -> Option<Focus> {
    let around = outline
        .scopes
        .iter()
        .filter(|scope| scope.span.range().contains(&offset));
    around.min_by_key(|scope| scope.span.range().len()).cloned()
}

impl Span {
    pub fn range(self) -> Range<usize> {
        self.start..self.end
    }
}

impl Focus {
    /// The innermost arm, which is what the replies call the case.
    pub fn case(&self) -> Option<&str> {
        self.path.last().map(String::as_str)
    }

    /// Whether `other` is the same proof and arm, wherever its text lies.
    pub fn same_place(&self, other: &Self) -> bool {
        self.spec == other.spec && self.path == other.path
    }

    /// Whether something the replies place in `spec`, and in `case` when
    /// they name one, belongs to the focus. Outside every arm the whole
    /// proof does.
    pub fn holds(&self, spec: &str, case: Option<&str>) -> bool {
        self.spec == spec && (self.path.is_empty() || self.case() == case)
    }

    /// As headers say it: the proof, then each arm.
    pub fn label(&self) -> String {
        let arms = self.path.iter().map(|arm| format!(" · case {arm}"));
        format!("{}{}", self.spec, arms.collect::<String>())
    }
}
