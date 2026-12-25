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
    /// What is wrong with an `allow` where lines could otherwise be
    /// looked for: nothing is looked for while it stands.
    pub offer_error: Option<Diagnostic>,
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
    /// The specs an `allow` offers to the search for missing lines at
    /// the cursor, in the order written. Names of one `allow` have the
    /// span of the whole line between them.
    #[serde(default)]
    pub allows: Vec<Offer>,
    /// The proof as a tree of suppositions, from a checker that holds it
    /// so. With it the lists above show one path of the tree only.
    pub tree: Option<Tree>,
}

/// A spec offered by an `allow`, and the `allow` that offers it.
#[derive(Clone, Debug, Deserialize)]
pub struct Offer {
    pub name: String,
    pub span: Span,
}

/// A proof as a tree of suppositions. Facts and goals sit under the
/// supposition they rest on; what rests on nothing sits at the root.
#[derive(Clone, Debug, Deserialize)]
pub struct Tree {
    /// The supposition that is none: the root's id.
    #[serde(default)]
    root: usize,
    /// In the order of the text.
    #[serde(default)]
    scopes: Vec<Supposition>,
    /// Every fact, with the supposition it sits under.
    #[serde(default)]
    facts: Vec<Placed>,
    #[serde(default)]
    goals: Vec<Sought>,
}

#[derive(Clone, Debug, Deserialize)]
struct Supposition {
    id: usize,
    parent: Option<usize>,
    /// The fact that is what is supposed; none at the root.
    assumption: Option<usize>,
    span: Option<Span>,
    /// Folded away: neither it nor anything under it is drawn.
    #[serde(default)]
    folded: bool,
    /// `arm` for an arm of an `if` or a `cases`; none for an `assume`.
    #[serde(default)]
    kind: String,
    /// Of an arm: all it supposes, by id, in order. A later arm of a
    /// `cases` supposes each earlier test failed before its own.
    #[serde(default)]
    assumptions: Vec<usize>,
    /// Of an arm: its test or `else` as written, and its braces with
    /// what is between them.
    heading_span: Option<Span>,
    body_span: Option<Span>,
    /// Of an arm: every row in it so far follows from what it supposes.
    #[serde(default)]
    gray: bool,
    /// Of an arm: all it supposes, as one formula.
    supposition: Option<String>,
}

/// A finished block or hypothesis used as the implication it shows.
#[derive(Clone, Debug, Deserialize)]
struct Conditional {
    formula: String,
    /// The fact under the supposition that is what the implication gives.
    body: usize,
    /// What was supposed, by id, from the outermost in.
    #[serde(default)]
    assumptions: Vec<usize>,
}

impl Supposition {
    /// All that is supposed, by id.
    fn supposed(&self) -> Vec<usize> {
        match self.assumptions.is_empty() {
            true => self.assumption.into_iter().collect(),
            false => self.assumptions.clone(),
        }
    }
}

/// A fact as the lists have it, and where in the tree it sits. A line
/// that gives a fact under several suppositions has one of these for each.
#[derive(Clone, Debug, Deserialize)]
struct Placed {
    id: usize,
    #[serde(default)]
    scope: usize,
    /// Of an implication that a supposition opened: the facts it became.
    /// The supposition with those beneath it is the implication, so it
    /// is not drawn as well.
    #[serde(default)]
    folded_into: Vec<usize>,
    /// The facts the line named after `by`, and every fact it used,
    /// those first; by id.
    #[serde(default)]
    cited: Vec<usize>,
    #[serde(default)]
    sources: Vec<usize>,
    /// What the checker remarks of the line. A remark is no premise.
    #[serde(default)]
    notices: Vec<Notice>,
    /// In an arm, with the cursor after it: `unrestrict` may lift it out.
    #[serde(default)]
    can_unrestrict: bool,
    /// Of a row `unpack` gave: it holds whatever the iff says.
    #[serde(default)]
    gray: bool,
    /// What a line that closes a supposition closed, by id.
    #[serde(default)]
    discharged: Vec<usize>,
    /// The blocks and hypotheses the line used as implications.
    #[serde(default)]
    conditional_inputs: Vec<Conditional>,
    #[serde(flatten)]
    fact: Fact,
}

/// A remark of the checker's on a line it accepted.
#[derive(Clone, Debug, Deserialize)]
struct Notice {
    /// `info`, `warning`, or a word added since.
    #[serde(default)]
    severity: String,
    message: String,
    /// The earlier facts the remark is about, by id.
    #[serde(default)]
    witnesses: Vec<usize>,
}

/// A remark as it is drawn on its row, and the places in the text of
/// the facts it is about.
#[derive(Clone, Debug, PartialEq)]
pub struct Remark<'a> {
    pub warning: bool,
    pub message: &'a str,
    pub about: Vec<Span>,
}

/// What is said of a fact's row on request: how the fact was got, the
/// places in the text of what it was got from, and the checker's remarks.
/// Of the row of an arm it says only what an arm has.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Detail<'a> {
    pub how: String,
    pub from: Vec<Span>,
    pub remarks: Vec<Remark<'a>>,
    /// Of a fact in an arm: `unrestrict` may lift it out from here.
    pub held: bool,
    /// Of an arm: its rows so far add nothing to what it supposes. Of a
    /// fact: it holds whatever it was unpacked from says.
    pub gray: bool,
    /// Of an arm: its braces with what is between them.
    pub arm: Option<Span>,
    /// Of an arm: whether an iff gave it one of its rows.
    pub from_iff: bool,
}

/// A goal of the tree.
#[derive(Clone, Debug, Deserialize)]
struct Sought {
    #[serde(default)]
    scope: usize,
    formula: String,
    #[serde(default)]
    met: bool,
    /// The statement it is of, to lead to; a reply may give none.
    span: Option<Span>,
    /// The facts that meet it, by id.
    #[serde(default)]
    witnesses: Vec<usize>,
    /// The blocks and hypotheses that meet it as implications.
    #[serde(default)]
    conditional_inputs: Vec<Conditional>,
}

/// A row of the tree as it is drawn: how deep it is set in, its formula
/// and where in the text it is. Where a row came from is not said.
#[derive(Clone, Debug, PartialEq)]
pub enum Row<'a> {
    /// What is supposed, and the line or the heading of an arm that
    /// supposes it. An arm has all it supposes as one formula.
    Supposition(usize, &'a str, Option<Span>),
    /// A fact, and the line that gave it.
    Fact(usize, &'a str, Span),
    /// A goal, whether it is met, and the statement it is of.
    Goal(usize, &'a str, bool, Option<Span>),
}

impl Tree {
    fn fact(&self, id: usize) -> Option<&Placed> {
        self.facts.iter().find(|fact| fact.id == id)
    }

    /// All that a supposition supposes, as one formula: the checker's own
    /// for an arm, and for an `assume` what it assumes.
    fn supposed<'a>(&'a self, scope: &'a Supposition) -> &'a str {
        let assumed = || {
            let first = scope.supposed().first().and_then(|id| self.fact(*id));
            first.map_or("", |fact| fact.fact.formula.as_str())
        };
        scope.supposition.as_deref().unwrap_or_else(assumed)
    }

    /// A block or a hypothesis used as the implication it shows: the
    /// implication, and in brackets where it was shown.
    fn shown(&self, conditional: &Conditional) -> String {
        let body = self.fact(conditional.body);
        let scope = body.and_then(|body| self.scopes.iter().find(|scope| scope.id == body.scope));
        let formula = &conditional.formula;
        match scope {
            Some(scope) if scope.kind == "arm" => format!("{formula} (from the block)"),
            Some(scope) => format!("{formula} (shown under {})", self.supposed(scope)),
            None => formula.clone(),
        }
    }

    /// Whether the proof has an arm of an `if` or a `cases`.
    pub fn has_arms(&self) -> bool {
        self.scopes.iter().any(|scope| scope.kind == "arm")
    }

    /// The braces of the innermost arm that `offset` is between.
    pub fn arm_at(&self, offset: usize) -> Option<Span> {
        let arms = self.scopes.iter().filter_map(|scope| scope.body_span);
        let around = arms.filter(|body| body.start < offset && offset < body.end);
        around.min_by_key(|body| body.end - body.start)
    }

    /// The rows in the order they are drawn, which is the order of the
    /// text: what rests on nothing is not set in, and each supposition
    /// has its own facts, goals and suppositions set in beneath it. A
    /// folded supposition is left out with all under it. Each fact has
    /// with it what is said of it on request, which names what its line
    /// cites as `source` has it.
    pub fn detailed<'a>(&'a self, source: &str) -> Vec<(Row<'a>, Option<Detail<'a>>)> {
        let mut rows = Vec::new();
        self.under(self.root, 0, source, &mut rows);
        rows
    }

    /// How a fact was got, in plain words, with the formulas it used.
    fn detail<'a>(&'a self, fact: &'a Placed, source: &str) -> Detail<'a> {
        let used = |ids: &[usize]| -> Vec<&Placed> {
            ids.iter().filter_map(|id| self.fact(*id)).collect()
        };
        let reason = &fact.fact.reason;
        // The checker gives a cited formula in its own spelling, so
        // `lnc(X())` comes back as `X or not X`. Where it says which
        // bytes of the text the reason is, those are what was typed.
        let typed = (fact.fact.reason_span)
            .and_then(|span| source.get(span.start..span.end))
            .map(|typed| typed.split_whitespace().collect::<Vec<_>>().join(" "))
            .filter(|typed| !typed.is_empty());
        let typed = typed.as_ref().unwrap_or(reason);
        // A fact that came with a supposition holds under it.
        let scope = self.scopes.iter().find(|scope| scope.id == fact.scope);
        let opened =
            scope.filter(|scope| fact.fact.reason_kind == "opened" && !scope.supposed().is_empty());
        // A line that closes a supposition: what was supposed, and what
        // was got under it.
        let closes = fact.fact.reason_kind == "discharge";
        // What an inner block supposed is part of the implication it shows.
        let inner = |id: &&usize| {
            let mut inputs = fact.conditional_inputs.iter();
            inputs.any(|conditional| conditional.assumptions.contains(id))
        };
        let mut closed = fact.discharged.iter().filter(|id| closes && !inner(id));
        let closed = closed.next().and_then(|id| self.fact(*id));
        let got = closed.and_then(|closed| {
            let under = |id: &&usize| {
                let source = self.fact(**id);
                source.is_some_and(|source| source.scope == closed.scope)
            };
            let got = fact
                .sources
                .iter()
                .filter(|id| !fact.discharged.contains(id));
            let row = got.filter(under).find_map(|id| self.fact(*id));
            let row = row.map(|row| row.fact.formula.clone());
            row.or_else(|| {
                fact.conditional_inputs
                    .first()
                    .map(|inner| self.shown(inner))
            })
        });
        let whole = (fact.cited.first()).and_then(|id| self.fact(*id));
        // A block or a hypothesis the line used as an implication is said
        // as the implication, not as the rows it was shown by. One the
        // line itself names is said with what it names.
        let part = |id: &usize, conditional: &Conditional| {
            conditional.body == *id || conditional.assumptions.contains(id)
        };
        let (cited, other): (Vec<&Conditional>, Vec<&Conditional>) = (fact.conditional_inputs)
            .iter()
            .partition(|conditional| fact.cited.contains(&conditional.body));
        let typed = match (fact.fact.reason_kind.as_str(), &cited[..]) {
            ("wide", [conditional]) => {
                let shown = self.shown(conditional);
                let from = shown.strip_prefix(conditional.formula.as_str());
                format!("{typed}{}", from.unwrap_or_default())
            }
            _ => typed.clone(),
        };
        // What a line cites is a row when a row it used has that formula,
        // or a block shows it. A line may cite what is no row: the checker
        // then says which rows it used instead, and those are named.
        let cited_row =
            !cited.is_empty() || (used(&fact.cited).iter()).any(|row| row.fact.formula == *reason);
        let head = match fact.fact.reason_kind.as_str() {
            "opened" if opened.is_some() => {
                format!("holds under {}", opened.map_or("", |by| self.supposed(by)))
            }
            "discharge" if got.is_some() => format!(
                "from {} giving {}",
                closed.map_or("", |fact| &fact.fact.formula),
                got.as_deref().unwrap_or_default()
            ),
            "unpack" if whole.is_some() => {
                format!(
                    "unpacked from {}",
                    whole.map_or("", |fact| &fact.fact.formula)
                )
            }
            "wide" if cited_row => format!("follows from {typed}"),
            // Said below, once the rows the line used are known.
            "wide" => String::new(),
            "unrestrict" => "lifted out of its braces by unrestrict".to_owned(),
            "cover" => format!("by cases on {typed}"),
            "application" => format!("got by the rule {typed}"),
            "substitution" => format!("got by putting equals for equals, by {typed}"),
            other => format!("got by {other}: {reason}"),
        };
        // What the line named is in the words above already.
        let named = |id: &usize| {
            let row = |id: &usize| self.fact(*id).map(|row| &row.fact.formula);
            (matches!(fact.fact.reason_kind.as_str(), "unrestrict" | "unpack")
                && fact.cited.contains(id))
                || (fact.fact.reason_kind == "wide"
                    && cited_row
                    && fact.cited.contains(id)
                    && row(id) == Some(reason))
                || opened.is_some_and(|by| by.supposed().contains(id))
                || (got.is_some() && fact.discharged.contains(id))
                || (got.is_some()
                    && self.fact(*id).is_some_and(|source| {
                        closed.is_some_and(|closed| source.scope == closed.scope)
                    }))
                || (fact.conditional_inputs.iter()).any(|conditional| part(id, conditional))
        };
        let rest: Vec<usize> = (fact.sources.iter().copied())
            .filter(|id| !named(id))
            .collect();
        let with = used(&rest);
        let with = with.iter().map(|fact| fact.fact.formula.clone());
        let with: Vec<String> = with
            .chain(other.iter().map(|conditional| self.shown(conditional)))
            .collect();
        let how = match (head.is_empty(), with.is_empty()) {
            (true, true) => format!("accepted as written, by {typed}"),
            (true, false) => format!("follows from {} (written: by {typed})", with.join(", ")),
            (false, true) => head,
            (false, false) => format!("{head} · with {}", with.join(", ")),
        };
        let how = match fact.gray {
            true => format!("{how} · always true, whatever the iff says"),
            false => how,
        };
        let spans = |ids: &[usize]| used(ids).iter().map(|fact| fact.fact.span).collect();
        let remarks = fact.notices.iter().map(|notice| Remark {
            warning: notice.severity == "warning",
            message: &notice.message,
            about: spans(&notice.witnesses),
        });
        Detail {
            how,
            from: spans(&fact.sources),
            remarks: remarks.collect(),
            held: fact.can_unrestrict,
            gray: fact.gray,
            ..Detail::default()
        }
    }

    fn under<'a>(
        &'a self,
        scope: usize,
        depth: usize,
        source: &str,
        rows: &mut Vec<(Row<'a>, Option<Detail<'a>>)>,
    ) {
        // What is supposed is the supposition's own row, not a fact under it.
        let own: Vec<usize> = (self.scopes.iter())
            .filter(|other| other.id == scope)
            .flat_map(Supposition::supposed)
            .collect();
        // Facts, goals and suppositions come in the order they were
        // written, each by where its span starts; among those of one
        // start, in the order the checker lists them.
        enum Child<'a> {
            Fact(&'a Placed),
            Goal(&'a Sought),
            Supposition(&'a Supposition),
        }
        let mut children: Vec<(usize, Child)> = Vec::new();
        let facts = self.facts.iter().filter(|fact| fact.scope == scope);
        // What `unpack` wrote is drawn though a supposition opened it.
        let facts =
            facts.filter(|fact| fact.folded_into.is_empty() || fact.fact.reason_kind == "unpack");
        for fact in facts.filter(|fact| !own.contains(&fact.id)) {
            children.push((fact.fact.span.start, Child::Fact(fact)));
        }
        // A goal met by a fact under the same supposition is that fact's
        // row already: it is not drawn a second time. One the checker
        // gives no place in the text comes last.
        let here = |id: &usize| self.fact(*id).is_some_and(|fact| fact.scope == scope);
        let goals = self.goals.iter().filter(|goal| goal.scope == scope);
        for goal in goals.filter(|goal| !(goal.met && goal.witnesses.iter().any(here))) {
            let start = goal.span.map_or(usize::MAX, |span| span.start);
            children.push((start, Child::Goal(goal)));
        }
        // The line that supposes a thing is the line of what is supposed.
        let line = |inner: &Supposition| {
            let supposed = inner.assumption.and_then(|id| self.fact(id));
            supposed.map(|fact| fact.fact.span).or(inner.span)
        };
        let inner = self
            .scopes
            .iter()
            .filter(|inner| inner.parent == Some(scope));
        // A supposition that names itself its own parent is not followed.
        for inner in inner.filter(|inner| !inner.folded && inner.id != scope) {
            let start = line(inner).map_or(usize::MAX, |span| span.start);
            children.push((start, Child::Supposition(inner)));
        }
        children.sort_by_key(|(start, _)| *start);
        for (_, child) in children {
            match child {
                Child::Fact(fact) => {
                    let row = Row::Fact(depth, &fact.fact.formula, fact.fact.span);
                    rows.push((row, Some(self.detail(fact, source))));
                }
                Child::Goal(goal) => {
                    // A goal a block meets says the implication the block
                    // shows, and points out what showed it.
                    let by = goal.conditional_inputs.iter();
                    let by: Vec<String> = by.map(|conditional| self.shown(conditional)).collect();
                    let met = (goal.met && !by.is_empty()).then(|| Detail {
                        how: format!("by {}", by.join(", ")),
                        from: (goal.witnesses.iter())
                            .filter_map(|id| self.fact(*id))
                            .map(|fact| fact.fact.span)
                            .collect(),
                        ..Detail::default()
                    });
                    rows.push((Row::Goal(depth, &goal.formula, goal.met, goal.span), met));
                }
                Child::Supposition(inner) => {
                    let formula = self.supposed(inner);
                    // Whether an iff gave the arm a row when it opened.
                    let from_iff = self.facts.iter().any(|fact| {
                        let first = fact.fact.inputs.first();
                        fact.scope == inner.id
                            && fact.fact.reason_kind == "opened"
                            && first.is_some_and(|input| input.kind == "equivalence")
                    });
                    // An arm leads to its heading, and says what an arm has.
                    let at = inner.heading_span.or(line(inner));
                    let arm = (inner.kind == "arm").then(|| Detail {
                        gray: inner.gray,
                        arm: inner.body_span,
                        from_iff,
                        ..Detail::default()
                    });
                    rows.push((Row::Supposition(depth, formula, at), arm));
                    self.under(inner.id, depth + 1, source, rows);
                }
            }
        }
    }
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
    #[serde(default)]
    pub reason: String,
    /// `assume`, `application`, `substitution`, or a kind added since.
    #[serde(default)]
    reason_kind: String,
    /// The line that gave the fact; empty for a fact no line gave.
    #[serde(default)]
    pub span: Span,
    /// The reason as the line has it, where a line gave one.
    reason_span: Option<Span>,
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
            Self::Unsupported => "Steps has not checked this text",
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
    /// The name with its parameters, as the text heads the spec. One with
    /// no parameters is its name alone, as the checker writes it.
    pub fn heading(&self) -> String {
        let parameters: Vec<String> = self.parameters.iter().map(Parameter::written).collect();
        match parameters.is_empty() {
            true => self.name.clone(),
            false => format!("{}({})", self.name, parameters.join(", ")),
        }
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
            "wide" => "follows from a formula in the proof".to_owned(),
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
