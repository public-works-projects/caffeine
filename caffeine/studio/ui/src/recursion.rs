//! The termination reply, as the worker serialises it. No language logic here.

use std::collections::BTreeMap;

use serde::Deserialize;

#[derive(Clone, Debug, Deserialize)]
pub struct Recursion {
    /// Why the text could not be read at all.
    pub error: Option<Place>,
    #[serde(default)]
    pub groups: Vec<Group>,
    #[serde(default)]
    pub partial_definitions: Vec<Partial>,
    /// The text with every proposed line in place, when the worker could
    /// place them, and the checker's status for that text.
    pub edited: Option<String>,
    pub edited_status: Option<String>,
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
}

#[derive(Clone, Debug, Deserialize)]
pub struct Row {
    pub caller: String,
    pub callee: String,
    pub case: Option<String>,
    pub line: usize,
    pub column: usize,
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

    /// Whether the proposed lines can be inserted: the worker placed them
    /// and the text they give is still read by the checker.
    pub fn insertable(&self) -> bool {
        self.edited.is_some() && self.edited_status.as_deref() != Some("input-error")
    }
}
