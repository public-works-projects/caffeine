//! The checker's reply, as the worker serialises it. No language logic here.

use serde::Deserialize;

#[derive(Clone, Debug, Deserialize)]
pub struct Reply {
    pub checked: bool,
    #[serde(default)]
    pub status: String,
    #[serde(default)]
    pub summary: String,
    /// The checked specs. The language has sent this list as `theorems`
    /// and is to send it as `specs`; either is read, one at a time.
    #[serde(default, alias = "theorems")]
    pub specs: Vec<Spec>,
    pub error: Option<Diagnostic>,
    /// Remarks that do not stop the text from being checked.
    #[serde(default)]
    pub warnings: Vec<String>,
    /// Every statement the text assumes without proof.
    #[serde(default)]
    pub postulates: Vec<String>,
    /// Every statement whose proof the text leaves unfinished.
    #[serde(default)]
    pub todo: Vec<String>,
}

#[derive(Clone, Debug, Deserialize)]
pub struct Spec {
    pub name: String,
    pub statement: String,
    /// What this spec's proof rests on, through everything it uses.
    #[serde(default)]
    pub postulates: Vec<String>,
    #[serde(default)]
    pub todo: Vec<String>,
}

#[derive(Clone, Debug, Deserialize)]
pub struct Diagnostic {
    pub line: usize,
    pub column: usize,
    pub message: String,
    /// Set for an open goal only.
    pub theorem: Option<String>,
    pub case: Option<String>,
    pub assignment: Option<Assignment>,
    /// The arms left open besides this one, in the order of the text.
    #[serde(default)]
    pub other_arms: Vec<Arm>,
}

/// One further open arm of the proof the diagnostic is about.
#[derive(Clone, Debug, Deserialize)]
pub struct Arm {
    pub case: Option<String>,
    pub line: usize,
    pub column: usize,
    pub message: String,
    pub assignment: Option<Assignment>,
}

/// Ground constraints the kernel retained when it left a goal open. It is
/// not a counterexample to the source.
#[derive(Clone, Debug, Deserialize)]
pub struct Assignment {
    #[serde(default)]
    pub values: Vec<GroundValue>,
    #[serde(default)]
    pub partial_datatypes: bool,
    #[serde(default)]
    pub truncated: bool,
}

#[derive(Clone, Debug, Deserialize)]
pub struct GroundValue {
    pub term: String,
    pub value: bool,
}

impl Reply {
    pub fn parse(json: &str) -> Result<Self, String> {
        serde_json::from_str(json).map_err(|err| format!("unreadable reply: {err}"))
    }

    /// An open goal: the text is well formed and a case is not proved.
    pub fn is_open(&self) -> bool {
        self.status == "open"
    }

    /// The headline for the answer pane.
    pub fn headline(&self) -> &'static str {
        match self.checked {
            true => "Checked",
            false => headline(&self.status),
        }
    }
}

/// The headline for a text that is not checked, by its status.
pub fn headline(status: &str) -> &'static str {
    match status {
        "open" => "Open",
        _ => "Input error",
    }
}
