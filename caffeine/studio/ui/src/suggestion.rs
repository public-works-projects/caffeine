//! The solver's reply, as the worker serialises it. No language logic here.

use serde::Deserialize;

use crate::{focus::Span, reply::Diagnostic, trace::Trace};

#[derive(Clone, Debug, Deserialize)]
pub struct Suggestion {
    #[serde(default)]
    pub cases: Vec<Case>,
    /// What the checker makes of the submitted text: its status, and the
    /// diagnostic when it is not checked. Apart from any proposal.
    pub status: Option<String>,
    pub diagnostic: Option<Diagnostic>,
    /// The complete source that replay accepted, when there is one.
    pub proposal: Option<String>,
    /// The same proposal as one replacement in the submitted text. The
    /// Steps writer sends it, and only when the whole proposal checked.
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

/// One case of one theorem. Only the parts some view shows are kept.
#[derive(Clone, Debug, Deserialize)]
pub struct Case {
    pub theorem: String,
    pub name: String,
    /// Which statement check of the arm the page is for, counted from
    /// zero; none for the arm's result.
    pub check_index: Option<usize>,
    #[serde(default)]
    pub checked: bool,
    /// The part of the submitted text the page is about.
    pub source_range: Option<Span>,
    /// The steps of the run that worked on this page, by index.
    #[serde(default)]
    pub trace_steps: Vec<usize>,
    /// Set when the page is for a decrease a recursive use needs.
    pub decrease: Option<Decrease>,
    /// What the Steps writer was to reach, as Steps writes it.
    pub goal: Option<String>,
    /// What Z3 said, in words; empty when it was not asked.
    #[serde(default)]
    pub solver: String,
    #[serde(default)]
    pub lines: Vec<String>,
    #[serde(default)]
    pub notes: Vec<String>,
    #[serde(default)]
    pub dependencies: Vec<String>,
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
    /// Where in the submitted text each of them is, when it is there.
    #[serde(default)]
    pub origin_spans: Vec<Option<Span>>,
    /// Why each declaration of the query is there, in the text's order.
    #[serde(default)]
    pub declaration_origins: Vec<String>,
    /// The `allow` lines the proposal did not need; none before a proposal.
    pub unused_allows: Option<Vec<Allow>>,
    /// The rules the Steps search could have used and was not offered.
    #[serde(default)]
    pub not_offered: Vec<String>,
    /// Events that could not be put as Caffeine instances, by index into
    /// the observations, and events that were put aside.
    #[serde(default)]
    pub untranslatable_events: Vec<EventNote>,
    #[serde(default)]
    pub unused_events: Vec<EventNote>,
    /// The events that carry typed evidence, by index into the observations.
    #[serde(default)]
    pub typed_events: Vec<TypedEvent>,
    /// Where a proposed arithmetic line came from, when there is one.
    pub arithmetic_origin: Option<ArithmeticOrigin>,
    #[serde(default)]
    pub warnings: Vec<String>,
    /// Everything Z3 reported while it ran, in order, in words.
    #[serde(default)]
    pub observations: Vec<String>,
    /// The bridge's tag for each observation, by index; none for an event
    /// whose envelope could not be read.
    #[serde(default)]
    pub event_kinds: Vec<Option<String>>,
    /// The assertions as Z3 held them at each stage; empty when it was not asked.
    #[serde(default)]
    pub snapshots: Vec<Snapshot>,
}

/// The statement a recursive use needs checked before it, and where that
/// use is in the submitted text, one-based, when it is there.
#[derive(Clone, Debug, Deserialize)]
pub struct Decrease {
    pub line: Option<usize>,
    pub column: Option<usize>,
    pub statement: String,
}

#[derive(Clone, Debug, Deserialize)]
pub struct TypedEvent {
    /// Zero-based, into the case's observations.
    pub index: usize,
    pub kind: String,
    #[serde(default)]
    pub data: serde_json::Value,
}

/// `kind` is `solver`, with the zero-based index of the event, or `source`.
#[derive(Clone, Debug, Deserialize)]
pub struct ArithmeticOrigin {
    pub kind: String,
    pub event: Option<usize>,
}

#[derive(Clone, Debug, Deserialize)]
pub struct Allow {
    pub line: usize,
    pub name: String,
}

#[derive(Clone, Debug, Deserialize)]
pub struct EventNote {
    /// Zero-based, into the case's observations.
    pub index: usize,
    /// A stable code.
    pub reason: String,
    /// The same in words.
    pub message: Option<String>,
}

#[derive(Clone, Debug, Deserialize)]
pub struct SolverResult {
    pub answer: String,
    /// Z3's reason for an unknown answer, when it supplied one.
    pub reason_unknown: Option<String>,
}

/// The assertions inside Z3 at one stage. A reply may still carry the
/// retired compact rendering; it is not read.
#[derive(Clone, Debug, Deserialize)]
pub struct Snapshot {
    pub name: String,
    /// The text, or the reason there is none when `ordered_error` is set.
    #[serde(default)]
    pub ordered: String,
    pub ordered_error: Option<String>,
    /// False for a typed observation: its text is for reading only and is
    /// not source the language can take back.
    pub copyable: Option<bool>,
    /// How the assertions differ from the stage before.
    #[serde(default)]
    pub changes: Vec<String>,
}

impl Suggestion {
    pub fn parse(json: &str) -> Result<Self, String> {
        serde_json::from_str(json).map_err(|err| format!("unreadable reply: {err}"))
    }
}
