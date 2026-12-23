//! The Steps checker's reply, as the worker serialises it. No language
//! logic here: what a proof holds and why are the checker's to say.

use std::collections::HashMap;

use serde::Deserialize;

use crate::{
    focus::Span,
    reply::{self, Form},
};

/// The name the checker gives itself in its reply.
const NAME: &str = "steps";

#[derive(Clone, Debug, Deserialize)]
pub struct Reply {
    checker: String,
    /// Whether the whole text is checked; the status says the same and more.
    checked: bool,
    pub status: String,
    /// The first thing wrong with the whole text, wherever the cursor is.
    pub error: Option<Diagnostic>,
    /// The postulates admitted in the part of the text that was read.
    #[serde(default)]
    pub postulates: Vec<String>,
    /// How the text wrote each of them: `inline` or `separate`.
    pub postulate_forms: Option<HashMap<String, String>>,
    /// The specs whose proofs were completed.
    #[serde(default)]
    pub specs: Vec<Spec>,
    /// The state coming into the cursor; none outside a proof that was
    /// reached.
    pub scope: Option<Scope>,
}

#[derive(Clone, Debug, Deserialize)]
pub struct Diagnostic {
    pub message: String,
    pub span: Span,
}

#[derive(Clone, Debug, Deserialize)]
pub struct Spec {
    pub name: String,
    #[serde(default)]
    pub parameters: Vec<Parameter>,
    pub statement: String,
    /// What the proof rests on, through everything it uses.
    #[serde(default)]
    pub postulates: Vec<String>,
}

#[derive(Clone, Debug, Deserialize)]
pub struct Parameter {
    pub name: String,
    pub sort: String,
}

#[derive(Clone, Debug, Deserialize)]
pub struct Scope {
    pub spec: String,
    #[serde(default)]
    pub parameters: Vec<Parameter>,
    /// The proof block.
    pub span: Span,
    /// What is still to be shown; none once `close` was accepted.
    pub goal: Option<String>,
    /// In the order the proof's lines gave them.
    #[serde(default)]
    pub facts: Vec<Fact>,
}

#[derive(Clone, Debug, Deserialize)]
pub struct Fact {
    pub formula: String,
    /// `assume`, or the rule applied as the line has it.
    pub reason: String,
    /// The line that gave the fact.
    pub span: Span,
    /// What an application was given: first the earlier fact it took as
    /// its premise, then the statement of the rule. None for `assume`.
    #[serde(default)]
    pub inputs: Vec<Span>,
}

/// What the checker says of the whole text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    Checked,
    Open,
    Invalid,
    /// The text uses something this checker does not read yet. It is not
    /// a verdict on the text.
    Unsupported,
    /// A word this reader does not know.
    Unknown,
}

impl Status {
    /// The headline of the answer.
    pub fn headline(self) -> &'static str {
        match self {
            Self::Checked => "Checked",
            Self::Open => "Open",
            Self::Invalid => "Rejected",
            Self::Unsupported => "Steps does not support this yet",
            Self::Unknown => "Steps gave a status Studio does not know",
        }
    }
}

impl Reply {
    /// A reply that does not name Steps as its checker is not read: what
    /// is shown as Steps' must be Steps'.
    pub fn parse(json: &str) -> Result<Self, String> {
        let reply: Self =
            serde_json::from_str(json).map_err(|err| format!("unreadable Steps reply: {err}"))?;
        match reply.checker.as_str() {
            NAME => Ok(reply),
            other => Err(format!("the reply names the checker `{other}`, not Steps")),
        }
    }

    pub fn status(&self) -> Status {
        match self.status.as_str() {
            // The two say one thing, or the reply is not understood.
            "checked" if self.checked => Status::Checked,
            "checked" => Status::Unknown,
            _ if self.checked => Status::Unknown,
            "open" => Status::Open,
            "invalid" => Status::Invalid,
            "unsupported" => Status::Unsupported,
            _ => Status::Unknown,
        }
    }

    /// The names by the form each was written in; see `reply::by_form`.
    pub fn by_form<'a>(&self, names: &'a [String]) -> Vec<(Form, Vec<&'a str>)> {
        reply::by_form(self.postulate_forms.as_ref(), names)
    }
}

impl Parameter {
    /// As the text declares it.
    pub fn written(&self) -> String {
        format!("{}: {}", self.name, self.sort)
    }
}

impl Spec {
    /// The name with its parameters, as the text heads the spec.
    pub fn heading(&self) -> String {
        let parameters: Vec<String> = self.parameters.iter().map(Parameter::written).collect();
        format!("{}({})", self.name, parameters.join(", "))
    }
}

impl Fact {
    /// Whether the fact was assumed, which is the one reason the checker
    /// names that is not an application.
    pub fn assumed(&self) -> bool {
        self.reason == "assume"
    }
}
