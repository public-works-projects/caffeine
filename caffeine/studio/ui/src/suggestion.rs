//! The solver's reply, as the worker serialises it. No language logic here.

use serde::{Deserialize, de::IgnoredAny};

#[derive(Clone, Debug, Deserialize)]
pub struct Suggestion {
    #[serde(default)]
    pub cases: Vec<Case>,
    /// The complete source that replay accepted, when there is one.
    pub proposal: Option<String>,
    /// Why there is no session at all.
    pub error: Option<String>,
    /// The solver module must not be used again.
    #[serde(default)]
    pub solver_failed: bool,
}

/// One case of one theorem. Only the parts the answer shows are kept.
#[derive(Clone, Debug, Deserialize)]
pub struct Case {
    pub theorem: String,
    pub name: String,
    #[serde(default)]
    pub checked: bool,
    /// What Z3 said, in words; empty when it was not asked.
    #[serde(default)]
    pub solver: String,
    #[serde(default)]
    pub lines: Vec<String>,
    #[serde(default)]
    pub notes: Vec<String>,
    #[serde(default)]
    pub dependencies: Vec<String>,
    #[serde(default)]
    observations: Vec<IgnoredAny>,
    #[serde(default)]
    snapshots: Vec<IgnoredAny>,
}

impl Suggestion {
    pub fn parse(json: &str) -> Result<Self, String> {
        serde_json::from_str(json).map_err(|err| format!("unreadable reply: {err}"))
    }
}

impl Case {
    pub fn observations(&self) -> usize {
        self.observations.len()
    }

    pub fn snapshots(&self) -> usize {
        self.snapshots.len()
    }
}
