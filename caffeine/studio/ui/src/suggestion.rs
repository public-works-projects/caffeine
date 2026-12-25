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
    /// False when the finder could not write a proof that says why and
    /// only lists rule instances; none when there is no proposal.
    pub explained: Option<bool>,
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
    /// How far in the line is set, counted from the place it is put.
    #[serde(default)]
    pub depth: usize,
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

/// A line of the proposal as the text will read with it.
#[derive(Debug, PartialEq)]
pub enum Shown<'a> {
    /// The line left empty between the rules and the argument.
    Blank,
    /// A line the edit leaves as it was, `indent` columns in.
    Kept { indent: usize, text: &'a str },
    /// The writer's line at `line` of the reply's lines.
    New { indent: usize, line: usize },
    /// The writer's line put between what its line has already, such as
    /// the heading of its case and the braces: `text` is all of it.
    Within {
        indent: usize,
        line: usize,
        text: String,
    },
}

impl Suggestion {
    /// The edit's text line by line, as it will stand in `source`: the
    /// writer's lines in their places, what the edit keeps between them,
    /// and the empty lines. Indentation is counted from the least indented
    /// line. None when there is no edit for `source`, or its text does not
    /// hold the writer's lines in their order.
    pub fn page(&self, source: &str) -> Option<Vec<Shown<'_>>> {
        (self.laid_out(source, false)).or_else(|| self.laid_out(source, true))
    }

    /// The page, where each of the writer's lines has a line to itself, or
    /// with `within` may also be a part of one.
    fn laid_out(&self, source: &str, within: bool) -> Option<Vec<Shown<'_>>> {
        let edit = self.edit.as_ref()?;
        let left = source.get(..edit.start)?.rsplit(['\r', '\n']).next()?;
        // The first piece goes on after what is left of its line. Behind
        // words, as `else {` behind a brace, it is as far in as they are.
        let spaces = |text: &str| text.chars().take_while(|c| c.is_whitespace()).count();
        let mut first = Some(spaces(left));
        let behind = !left.trim().is_empty();
        let mut next = 0;
        let mut rows = vec![];
        // What the edit leaves after itself on its last line.
        let right = source.get(edit.end..)?.split(['\r', '\n']).next()?;
        let last = edit.text.matches('\n').count();
        for (at, piece) in edit.text.split('\n').enumerate() {
            let text = piece.trim();
            let indent = match first.take() {
                Some(before) if behind => before,
                before => before.unwrap_or(0) + spaces(piece),
            };
            let line = self.lines.get(next);
            let written = line.is_some_and(|line| line.text == text);
            let part = within && line.is_some_and(|line| text.contains(&line.text));
            rows.push(match (text.is_empty(), written) {
                (true, _) => Shown::Blank,
                (_, true) => {
                    next += 1;
                    Shown::New {
                        indent,
                        line: next - 1,
                    }
                }
                (_, false) if part => {
                    next += 1;
                    Shown::Within {
                        indent,
                        line: next - 1,
                        text: match at == last {
                            true => format!("{piece}{right}").trim().to_owned(),
                            false => text.to_owned(),
                        },
                    }
                }
                (_, false) => Shown::Kept { indent, text },
            });
        }
        if next != self.lines.len() {
            return None;
        }
        while rows.last() == Some(&Shown::Blank) {
            rows.pop();
        }
        let first = rows.iter().position(|row| *row != Shown::Blank)?;
        rows.drain(..first);
        let indents = rows.iter().filter_map(|row| match row {
            Shown::Kept { indent, .. }
            | Shown::New { indent, .. }
            | Shown::Within { indent, .. } => Some(*indent),
            Shown::Blank => None,
        });
        let least = indents.min()?;
        for row in &mut rows {
            if let Shown::Kept { indent, .. }
            | Shown::New { indent, .. }
            | Shown::Within { indent, .. } = row
            {
                *indent -= least;
            }
        }
        Some(rows)
    }

    pub fn parse(json: &str) -> Result<Self, String> {
        serde_json::from_str(json).map_err(|err| format!("unreadable reply: {err}"))
    }
}
