//! The termination reply, as the language serialises it. No language logic here.

use std::collections::BTreeMap;

use serde::Deserialize;

use crate::{focus::Span, trace::Trace};

#[derive(Clone, Debug, Deserialize)]
pub struct Recursion {
    /// Why the text could not be read at all.
    pub error: Option<Place>,
    #[serde(default)]
    pub groups: Vec<Group>,
    #[serde(default)]
    pub partial_definitions: Vec<Partial>,
    /// The whole text with every proposed line in place, and whether that
    /// text is Checked. Both absent when the reply proposes no edit.
    pub edited: Option<String>,
    pub edited_checked: Option<bool>,
    /// The record of the search, step by step.
    pub trace: Option<Trace>,
}

#[derive(Clone, Debug, Deserialize)]
pub struct Place {
    pub line: usize,
    pub column: usize,
    pub message: String,
}

/// Proofs that use one another, directly or in a cycle.
#[derive(Clone, Debug, Deserialize)]
pub struct Group {
    pub members: Vec<String>,
    /// Each member's parameters, in declaration order.
    #[serde(default)]
    pub parameters: BTreeMap<String, Vec<String>>,
    /// The calls within the group; none when the table is unavailable.
    pub rows: Option<Vec<Row>>,
    pub error: Option<Place>,
    /// A `decreases` line for each member, when the search found them.
    pub proposal: Option<BTreeMap<String, String>>,
    /// Whether the group is checked as the text stands. A checked group is
    /// offered no edit.
    pub checked: Option<bool>,
    /// Where each member is in the submitted text, in member order, when
    /// the reply says.
    #[serde(default)]
    pub locations: Vec<Location>,
}

/// A member of a group in the submitted text: its spec, one-based, and
/// where its measure is or would go. An empty range is where to put one.
#[derive(Clone, Debug, Deserialize)]
pub struct Location {
    pub line: usize,
    pub column: usize,
    pub measure_range: Option<Span>,
}

#[derive(Clone, Debug, Deserialize)]
pub struct Row {
    pub caller: String,
    pub callee: String,
    pub case: Option<String>,
    pub line: usize,
    #[serde(default)]
    pub implicit: bool,
    /// One row per argument of the callee, one cell per parameter of the
    /// caller: `smaller`, `same` or `unknown`.
    #[serde(default)]
    pub relations: Vec<Vec<String>>,
}

#[derive(Clone, Debug, Deserialize)]
pub struct Partial {
    pub name: String,
    #[serde(default)]
    pub missing: Vec<String>,
}

impl Recursion {
    pub fn parse(json: &str) -> Result<Self, String> {
        serde_json::from_str(json).map_err(|err| format!("unreadable reply: {err}"))
    }
}
