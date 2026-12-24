//! The solver's reply, as the worker serialises it. No language logic here.

use serde::Deserialize;

use crate::{focus::Span, trace::Trace};

#[derive(Clone, Debug, Deserialize)]
pub struct Suggestion {
    #[serde(default)]
    pub cases: Vec<Case>,
    /// What Steps makes of the submitted text when it is not checked.
    /// Apart from any proposal.
    pub diagnostic: Option<Diagnostic>,
    /// The proposal as one replacement in the submitted text, sent only
    /// when Steps checked the text with it.
    pub edit: Option<Edit>,
    /// The Steps writer's lines, each with what Z3 reported for it and
    /// what Caffeine made, in the writer's order.
    #[serde(default)]
    pub lines: Vec<Written>,
    /// Why there is no session at all.
    pub error: Option<String>,
    /// The solver module must not be used again.
    #[serde(default)]
    pub solver_failed: bool,
    /// The record of the run, step by step.
    pub trace: Option<Trace>,
}

/// Where the submitted text is not checked, one-based, and why.
#[derive(Clone, Debug, Deserialize)]
pub struct Diagnostic {
    pub line: usize,
    pub column: usize,
    pub message: String,
}

/// The bytes `start..end` of the submitted text, and what to put there.
#[derive(Clone, Debug, Deserialize)]
pub struct Edit {
    pub start: usize,
    pub end: usize,
    pub text: String,
}

/// A line the Steps writer proposes.
#[derive(Clone, Debug, Deserialize)]
pub struct Written {
    pub text: String,
    /// Where the line says its formula came from, with its `by`; none
    /// for a line that says no such thing.
    pub reason: Option<String>,
    /// What Z3 reported that the line was written for; none for a line
    /// that answers no report of Z3's.
    pub observed: Option<Instance>,
    /// What the writer itself made: the formula, and what it follows from.
    pub constructed: Option<Made>,
}

/// A rule and the arguments Z3 reported it applied to.
#[derive(Clone, Debug, Deserialize)]
pub struct Instance {
    pub rule: String,
    #[serde(default)]
    pub arguments: Vec<String>,
}

#[derive(Clone, Debug, Deserialize)]
pub struct Made {
    /// `application`, `refl`, `substitution`, or a kind added since.
    #[serde(default)]
    pub kind: String,
    pub formula: String,
    /// The earlier facts the formula follows from, in order.
    #[serde(default)]
    pub premises: Vec<String>,
}

/// The writer's page for one proof. Only the parts some view shows are kept.
#[derive(Clone, Debug, Deserialize)]
pub struct Case {
    pub theorem: String,
    pub name: String,
    /// The part of the submitted text the page is about.
    pub source_range: Option<Span>,
    /// What the Steps writer was to reach, as Steps writes it.
    pub goal: Option<String>,
    /// What Z3 said, in words; empty when it was not asked.
    #[serde(default)]
    pub solver: String,
    /// The case's query as Caffeine text.
    #[serde(default)]
    pub query: String,
    /// The same query as the SMT-LIB script the solver is given.
    #[serde(default)]
    pub smt: String,
    /// Z3's own answer, when it gave one.
    pub solver_result: Option<SolverResult>,
    /// Where each assertion of the query comes from, in order.
    #[serde(default)]
    pub origins: Vec<String>,
    /// Why each declaration of the query is there, in the text's order.
    #[serde(default)]
    pub declaration_origins: Vec<String>,
    /// The `allow` lines the proposal did not need; none before a proposal.
    pub unused_allows: Option<Vec<Allow>>,
    /// The rules the Steps search could have used and was not offered.
    #[serde(default)]
    pub not_offered: Vec<String>,
}

#[derive(Clone, Debug, Deserialize)]
pub struct Allow {
    pub line: usize,
    pub name: String,
}

#[derive(Clone, Debug, Deserialize)]
pub struct SolverResult {
    pub answer: String,
    /// Z3's reason for an unknown answer, when it supplied one.
    pub reason_unknown: Option<String>,
}

impl Suggestion {
    pub fn parse(json: &str) -> Result<Self, String> {
        serde_json::from_str(json).map_err(|err| format!("unreadable reply: {err}"))
    }
}
