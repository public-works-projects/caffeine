//! The checker's reply, as the worker serialises it. No language logic here.

use serde::Deserialize;

#[derive(Clone, Debug, Deserialize)]
pub struct Reply {
    pub checked: bool,
    #[serde(default)]
    pub status: String,
    #[serde(default)]
    pub summary: String,
    #[serde(default)]
    pub theorems: Vec<Theorem>,
    pub error: Option<Diagnostic>,
}

#[derive(Clone, Debug, Deserialize)]
pub struct Theorem {
    pub name: String,
    pub statement: String,
}

#[derive(Clone, Debug, Deserialize)]
pub struct Diagnostic {
    pub line: usize,
    pub column: usize,
    pub message: String,
}

impl Reply {
    pub fn parse(json: &str) -> Result<Self, String> {
        serde_json::from_str(json).map_err(|err| format!("unreadable reply: {err}"))
    }

    /// The headline for the answer pane.
    pub fn headline(&self) -> &'static str {
        match (self.checked, self.status.as_str()) {
            (true, _) => "Checked",
            (false, "open") => "Open",
            (false, _) => "Input error",
        }
    }
}
