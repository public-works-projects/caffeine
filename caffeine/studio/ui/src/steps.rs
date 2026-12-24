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
    /// Whether the writer would ask Z3 about this text. A reply that
    /// does not say is taken to say no.
    #[serde(default)]
    can_suggest: bool,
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
    /// The whole declaration of the spec.
    pub spec_span: Option<Span>,
    /// What the proof rests on, through everything it uses.
    #[serde(default)]
    pub postulates: Vec<String>,
}

#[derive(Clone, Debug, Deserialize)]
pub struct Parameter {
    pub name: String,
    pub sort: String,
    /// The name where the spec binds it.
    pub span: Option<Span>,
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
    /// The part of the spec's statement the goal is.
    pub goal_span: Option<Span>,
    /// The parts of the goal, in order, each said to be met or not; none
    /// once `close` was accepted, and none from a checker that does not
    /// take a goal apart.
    #[serde(default)]
    pub goals: Vec<Goal>,
    /// In the order the proof's lines gave them. A conjunction is listed
    /// as its parts.
    #[serde(default)]
    pub facts: Vec<Fact>,
    /// The conjunctions the parts were taken from, each as its line gave
    /// it, with the reason and inputs of that line.
    #[serde(default)]
    pub conjunctions: Vec<Fact>,
}

/// One part of what a proof has to show.
#[derive(Clone, Debug, Deserialize)]
pub struct Goal {
    pub formula: String,
    #[serde(default)]
    pub met: bool,
    /// The facts in scope that meet it.
    #[serde(default)]
    pub witnesses: Vec<Witness>,
}

#[derive(Clone, Debug, Deserialize)]
pub struct Witness {
    pub formula: String,
    pub span: Span,
}

#[derive(Clone, Debug, Deserialize)]
pub struct Fact {
    pub formula: String,
    /// `assume`, or the rule applied as the line has it.
    pub reason: String,
    /// `assume`, `application`, `substitution`, or a kind added since.
    reason_kind: String,
    /// The line that gave the fact.
    pub span: Span,
    /// What an application was given, each said to be a premise or the
    /// rule. None for `assume`.
    #[serde(default)]
    inputs: Vec<Input>,
    /// Of a part of a conjunction: which part, from zero.
    pub part: Option<usize>,
    /// The earlier formulas an application or a local implication
    /// actually used, in the order of its premises.
    #[serde(default)]
    pub witnesses: Vec<String>,
    /// What each of those was needed for: the condition it met, or none
    /// where it goes on meeting the condition of the one before it. A
    /// reply may have no such list.
    #[serde(default)]
    pub needed: Vec<Option<String>>,
}

#[derive(Clone, Debug, Deserialize)]
struct Input {
    #[serde(flatten)]
    span: Span,
    /// `premise` or `equality`, lines of the proof; `rule`, a
    /// declaration; or a kind added since.
    kind: String,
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

    /// Whether the checker says its writer has a place to add lines.
    pub fn can_suggest(&self) -> bool {
        self.can_suggest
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

impl Goal {
    /// What met the goal, in plain words: a goal met by something other
    /// than itself, as an `or` is by one of its sides, says both.
    pub fn found(&self) -> Option<String> {
        let found: Vec<&str> = (self.witnesses.iter())
            .map(|witness| witness.formula.as_str())
            .collect();
        match found[..] {
            [] => None,
            [same] if same == self.formula => Some(format!("{same} is in scope")),
            _ => Some(format!(
                "needed {}; found {}",
                self.formula,
                found.join(", ")
            )),
        }
    }
}

impl Scope {
    /// The conjunction a part was taken from: the one on the part's line.
    pub fn whole(&self, part: &Fact) -> Option<&Fact> {
        let on_line = |whole: &&Fact| whole.span == part.span;
        self.conjunctions
            .iter()
            .find(on_line)
            .filter(|_| part.conjunct())
    }
}

impl Fact {
    /// A part of a conjunction as its tooltip says it: which part of
    /// what, and how the whole was got.
    pub fn part_of(&self, whole: &Fact) -> String {
        let which = self
            .part
            .map_or_else(|| "a part".to_owned(), |part| format!("part {}", part + 1));
        let got = match whole.assumed() {
            true => "assumed".to_owned(),
            false => format!("got by {}", whole.reason),
        };
        format!("{which} of {}, which was {got}", whole.formula)
    }

    /// Whether the checker says the fact was assumed.
    pub fn assumed(&self) -> bool {
        self.reason_kind == "assume"
    }

    /// Whether the checker says the fact is one part of a conjunction.
    pub fn conjunct(&self) -> bool {
        self.reason_kind == "conjunct"
    }

    /// How a fact that was not assumed was got, in plain words, with the
    /// earlier formulas it used where the checker names them. A kind this
    /// reader has not met is said as the checker names it.
    pub fn how(&self) -> String {
        let how = match self.reason_kind.as_str() {
            "application" => "got by a rule".to_owned(),
            "substitution" => "got by putting equals for equals".to_owned(),
            "implication" => "got by an implication in the proof".to_owned(),
            other => format!("got by {other}"),
        };
        let used = self.used();
        match used.is_empty() {
            true => how,
            false => format!("{how} · {}", used.join(" · ")),
        }
    }

    /// What the step used, condition by condition, in plain words. A
    /// condition met by something other than itself, as an `or` is by
    /// one of its sides, says both. Without the checker's word on what
    /// was needed, what was used is all there is to say.
    fn used(&self) -> Vec<String> {
        if self.needed.len() != self.witnesses.len() {
            return match self.witnesses.is_empty() {
                true => Vec::new(),
                false => vec![format!("used {}", self.witnesses.join(", "))],
            };
        }
        let mut conditions: Vec<(Option<&str>, Vec<&str>)> = Vec::new();
        for (needed, found) in self.needed.iter().zip(&self.witnesses) {
            match (needed, conditions.last_mut()) {
                // No word on what was needed: the condition before goes on.
                (None, Some(condition)) => condition.1.push(found),
                (needed, _) => conditions.push((needed.as_deref(), vec![found])),
            }
        }
        let said = conditions.into_iter().map(|(needed, found)| match needed {
            Some(needed) if found != [needed] => {
                format!("needed {needed}; found {}", found.join(", "))
            }
            _ => format!("used {}", found.join(", ")),
        });
        said.collect()
    }

    /// Everything the fact was got from.
    pub fn inputs(&self) -> Vec<Span> {
        self.inputs.iter().map(|input| input.span).collect()
    }

    /// The declaration of the rule an application applied.
    pub fn rule(&self) -> Option<Span> {
        let rule = self.inputs.iter().find(|input| input.kind == "rule")?;
        Some(rule.span)
    }
}
