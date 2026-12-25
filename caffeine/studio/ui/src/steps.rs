//! The checker's reply, as the worker serialises it. No language
//! logic here: what a proof holds and why are the checker's to say.

use std::collections::HashMap;

use serde::Deserialize;

use crate::{
    focus::Span,
    reply::{self, Form},
};

/// The name the checker gives itself in its reply.
const NAME: &str = "caffeine";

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
    /// The names of the definitions the checker accepted.
    #[serde(default)]
    pub definitions: Vec<String>,
    /// The postulates admitted in the part of the text that was read.
    #[serde(default)]
    pub postulates: Vec<String>,
    /// How the text wrote each of them: `inline` or `separate`.
    pub postulate_forms: Option<HashMap<String, String>>,
    /// The specs whose proofs were completed, one for each such proof.
    #[serde(default)]
    pub specs: Vec<Spec>,
    /// Every proof in the part of the text that was read, in order. A
    /// spec may have several.
    #[serde(default)]
    pub proofs: Vec<Proof>,
    /// Whether the writer would ask Z3 about this text. A reply that
    /// does not say is taken to say no.
    #[serde(default)]
    can_suggest: bool,
    /// The state coming into the cursor; none outside a proof that was
    /// reached.
    pub scope: Option<Scope>,
}

/// A proof, known by where it is: its spec's name may be another's too.
#[derive(Clone, Debug, Deserialize)]
pub struct Proof {
    pub spec: String,
    /// The proof block.
    pub span: Span,
    /// Of a proof whose lines all hold: the statements it uses, or is
    /// proved together with, that are not proved yet.
    #[serde(default)]
    pub waits: Vec<String>,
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
    /// The proof this entry is for: a spec is listed once for each.
    pub proof_span: Option<Span>,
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
    /// The specs an `allow` offers to the search for missing lines at
    /// the cursor, in the order written. Names of one `allow` have the
    /// span of the whole line between them.
    #[serde(default)]
    pub allows: Vec<Offer>,
    /// The declaration of the spec that is being proved.
    spec_span: Option<Span>,
    /// How many rows the checker cut short to keep its reply small.
    #[serde(default)]
    pub cut: usize,
    /// The proof as a tree of suppositions.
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
    /// The declaration of the spec that is being proved, from the scope.
    #[serde(skip)]
    own: Option<Span>,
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
    /// Every block begun before the cursor.
    #[serde(default)]
    blocks: Vec<Block>,
    /// What each `terminates` above the cursor asks. They are notes: a
    /// proof is finished without them.
    #[serde(default)]
    pub terminates: Vec<Awaited>,
}

/// A use that a `terminates` asks about, and the checker's answer.
#[derive(Clone, Debug, Deserialize)]
pub struct Awaited {
    /// The use, as the checker writes it.
    #[serde(rename = "use")]
    pub call: String,
    pub span: Span,
    #[serde(default)]
    pub met: bool,
    /// Why it is not met; none also while there is no answer yet.
    pub message: Option<String>,
}

impl Awaited {
    /// The answer in words.
    pub fn said(&self) -> &str {
        match (self.met, &self.message) {
            (true, _) => "met",
            (false, Some(message)) => message,
            (false, None) => "no answer yet at the cursor",
        }
    }
}

/// A block of arms, finished or not.
#[derive(Clone, Debug, Deserialize)]
struct Block {
    #[serde(default)]
    arms: Vec<Arm>,
    /// What the checker says of the finished block, such as that it
    /// lifts nothing and which case is missing.
    note: Option<Notice>,
}

/// What a lifted row is in one branch of its block.
#[derive(Clone, Debug, Deserialize)]
struct Shared {
    #[serde(default)]
    rows: Vec<usize>,
}

#[derive(Clone, Debug, Deserialize)]
struct Arm {
    /// The supposition that the arm is.
    scope: usize,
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
    /// Of an arm: its condition as written, with its `else`.
    heading: Option<String>,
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
    /// The blocks and hypotheses the line used as implications.
    #[serde(default)]
    conditional_inputs: Vec<Conditional>,
    /// Of a row a block lifted: its rows in each branch.
    #[serde(default)]
    branches: Vec<Shared>,
    /// Of a row lifted by `unrestrict`: the rule named on its own line,
    /// when the row still rests on it outside the braces.
    rule: Option<String>,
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

    /// The supposition that what a conditional gives was shown under.
    fn shown_under(&self, conditional: &Conditional) -> Option<&Supposition> {
        let body = self.fact(conditional.body)?;
        self.scopes.iter().find(|scope| scope.id == body.scope)
    }

    /// The branch that a conditional is, when it is one: its heading, and
    /// its place in the text from its heading to its closing brace.
    fn branch(&self, conditional: &Conditional) -> Option<(&str, Option<Span>)> {
        let scope = self.shown_under(conditional)?;
        let heading = scope.heading.as_deref().filter(|_| scope.kind == "arm")?;
        let whole = scope.heading_span.zip(scope.body_span);
        let whole = whole.map(|(heading, body)| Span {
            start: heading.start,
            end: body.end,
        });
        Some((heading, whole))
    }

    /// A block or a hypothesis used as the implication it shows: the
    /// implication, and in brackets where it was shown.
    fn shown(&self, conditional: &Conditional) -> String {
        let scope = self.shown_under(conditional);
        let formula = &conditional.formula;
        match scope {
            Some(scope) if scope.kind == "arm" => format!("{formula} (from the block)"),
            Some(scope) => format!("{formula} (shown under {})", self.supposed(scope)),
            None => formula.clone(),
        }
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

    /// Whether the rule a line applied is the statement being proved.
    fn uses_itself(&self, fact: &Placed) -> bool {
        let mut rules = fact.fact.inputs.iter().filter(|input| input.kind == "rule");
        self.own.is_some() && rules.any(|rule| Some(rule.span) == self.own)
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
        let whole = (fact.cited.first()).and_then(|id| self.fact(*id));
        // A part of an `and` rests on the row that says the whole.
        let joined = (fact.sources.first()).and_then(|id| self.fact(*id));
        // A block or a hypothesis the line used as an implication is said
        // as the implication, not as the rows it was shown by. One the
        // line itself names is said with what it names.
        let part = |id: &usize, conditional: &Conditional| {
            conditional.body == *id || conditional.assumptions.contains(id)
        };
        let (cited, other): (Vec<&Conditional>, Vec<&Conditional>) = (fact.conditional_inputs)
            .iter()
            .partition(|conditional| fact.cited.contains(&conditional.body));
        // A line in a branch that used an earlier branch of its block says
        // so by its heading.
        let within = scope.is_some_and(|scope| scope.kind == "arm");
        let earlier = |conditional: &&Conditional| {
            let under = self.shown_under(conditional);
            within
                && self.branch(conditional).is_some()
                && under.map(|under| under.parent) == scope.map(|scope| scope.parent)
        };
        let (cases, other): (Vec<&Conditional>, Vec<&Conditional>) =
            other.into_iter().partition(earlier);
        let cases: Vec<(&str, Option<Span>)> = (cases.iter())
            .filter_map(|conditional| self.branch(conditional))
            .collect();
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
            "unpack" if whole.is_some() => {
                format!(
                    "unpacked from {}",
                    whole.map_or("", |fact| &fact.fact.formula)
                )
            }
            "conjunct" if joined.is_some() => {
                format!("part of {}", joined.map_or("", |fact| &fact.fact.formula))
            }
            "wide" if cited_row => format!("follows from {typed}"),
            // Said below, once the rows the line used are known.
            "wide" => String::new(),
            "unrestrict" => match &fact.rule {
                Some(rule) => {
                    format!("lifted out of its braces by unrestrict · got by the rule {rule}")
                }
                None => "lifted out of its braces by unrestrict".to_owned(),
            },
            "cover" => format!("by cases on {typed}"),
            "application" if self.uses_itself(fact) => {
                format!("got by {typed}: this proof uses its own statement, for something smaller")
            }
            "application" => format!("got by the rule {typed}"),
            "cut" => "cut short: the proof is too long to show in full".to_owned(),
            "lifted" => "shared by every branch".to_owned(),
            other => format!("got by {other}: {reason}"),
        };
        // What the line named is in the words above already.
        let named = |id: &usize| {
            let row = |id: &usize| self.fact(*id).map(|row| &row.fact.formula);
            (matches!(fact.fact.reason_kind.as_str(), "unrestrict" | "unpack")
                && fact.cited.contains(id))
                || (fact.fact.reason_kind == "conjunct" && fact.sources.first() == Some(id))
                || (fact.fact.reason_kind == "wide"
                    && cited_row
                    && fact.cited.contains(id)
                    && row(id) == Some(reason))
                || opened.is_some_and(|by| by.supposed().contains(id))
                || fact.branches.iter().any(|branch| branch.rows.contains(id))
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
        let headings: Vec<&str> = cases.iter().map(|(heading, _)| *heading).collect();
        let how = match headings.len() {
            0 => how,
            1 => format!("{how} · uses the branch {} above", headings[0]),
            _ => format!("{how} · uses the branches {} above", headings.join(", ")),
        };
        let how = match fact.gray {
            true => format!("{how} · always true, whatever the iff says"),
            false => how,
        };
        let spans =
            |ids: &[usize]| -> Vec<Span> { used(ids).iter().map(|fact| fact.fact.span).collect() };
        let mut from = spans(&fact.sources);
        from.extend(cases.iter().filter_map(|(_, whole)| *whole));
        // What every branch shares points at its line in each branch.
        let shared = fact.branches.iter().flat_map(|branch| &branch.rows);
        from.extend(
            shared
                .filter_map(|id| self.fact(*id))
                .map(|row| row.fact.span),
        );
        let remarks = fact.notices.iter().map(|notice| Remark {
            warning: notice.severity == "warning",
            message: &notice.message,
            about: spans(&notice.witnesses),
        });
        Detail {
            how,
            from,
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
            // What a block lifts comes after the block.
            let at = match fact.fact.reason_kind == "lifted" {
                true => fact.fact.span.end,
                false => fact.fact.span.start,
            };
            children.push((at, Child::Fact(fact)));
        }
        // A goal met by a fact under the same supposition that says the
        // same is that fact's row already: it is not drawn a second time.
        // A goal that `close` got from other rows is drawn, and says them. One the checker
        // gives no place in the text comes last.
        let goals = self.goals.iter().filter(|goal| goal.scope == scope);
        let drawn = |goal: &&Sought| {
            let row = |id: &usize| {
                let fact = self.fact(*id);
                fact.is_some_and(|fact| fact.scope == scope && fact.fact.formula == goal.formula)
            };
            !(goal.met && goal.witnesses.iter().any(row))
        };
        for goal in goals.filter(drawn) {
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
                    let shown = goal.conditional_inputs.iter();
                    let shown = shown.map(|conditional| self.shown(conditional));
                    let part = |id: &&usize| {
                        (goal.conditional_inputs.iter()).any(|conditional| {
                            conditional.body == **id || conditional.assumptions.contains(id)
                        })
                    };
                    let used = goal.witnesses.iter().filter(|id| !part(id));
                    let used = used.filter_map(|id| self.fact(*id));
                    let used = used.map(|fact| fact.fact.formula.clone());
                    let by: Vec<String> = used.chain(shown).collect();
                    let met = (goal.met && !by.is_empty()).then(|| Detail {
                        how: format!("follows from {}", by.join(", ")),
                        from: (goal.witnesses.iter())
                            .filter_map(|id| self.fact(*id))
                            .map(|fact| fact.fact.span)
                            .collect(),
                        ..Detail::default()
                    });
                    rows.push((Row::Goal(depth, &goal.formula, goal.met, goal.span), met));
                }
                Child::Supposition(inner) => {
                    // A branch of a block is drawn by its heading, and
                    // says all that it supposes when that is more.
                    let supposed = self.supposed(inner);
                    let heading = inner.heading.as_deref().filter(|_| inner.kind == "arm");
                    let formula = heading.unwrap_or(supposed);
                    let how = match heading {
                        Some(heading) if heading != supposed => {
                            format!("the branch {heading}: {supposed}")
                        }
                        _ => String::new(),
                    };
                    // What the checker says of a finished block is said
                    // on its last branch.
                    let last =
                        |block: &&Block| block.arms.last().is_some_and(|arm| arm.scope == inner.id);
                    let note = self.blocks.iter().find(last);
                    let note = note.and_then(|block| block.note.as_ref());
                    let remarks = note.map(|note| Remark {
                        warning: note.severity == "warning",
                        message: &note.message,
                        about: Vec::new(),
                    });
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
                        how,
                        remarks: remarks.into_iter().collect(),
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

#[derive(Clone, Debug, Deserialize)]
pub struct Fact {
    pub formula: String,
    /// `assume`, or the rule applied as the line has it.
    #[serde(default)]
    pub reason: String,
    /// `assume`, `application`, `wide`, or a kind added since.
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
}

#[derive(Clone, Debug, Deserialize)]
struct Input {
    /// `premise` or `equality`, lines of the proof; `rule`, a
    /// declaration; or a kind added since.
    kind: String,
    /// Its place in the text.
    #[serde(flatten)]
    span: Span,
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
            Self::Unsupported => "Caffeine has not checked this text",
            Self::Unknown => "Caffeine gave a status Studio does not know",
        }
    }
}

impl Reply {
    /// A reply that does not name Caffeine as its checker is not read: what
    /// is shown as Caffeine's must be Caffeine's.
    pub fn parse(json: &str) -> Result<Self, String> {
        let mut reply: Self =
            serde_json::from_str(json).map_err(|err| format!("unreadable reply: {err}"))?;
        if let Some(scope) = &mut reply.scope
            && let Some(tree) = &mut scope.tree
        {
            tree.own = scope.spec_span;
        }
        match reply.checker.as_str() {
            NAME => Ok(reply),
            other => Err(format!(
                "the reply names the checker `{other}`, not Caffeine"
            )),
        }
    }

    /// Whether the finder is to be asked: the checker says it has a place
    /// to add lines, or leaves the proof open and gives no reason why not.
    /// The finder then says itself why it adds nothing.
    pub fn ask_finder(&self) -> bool {
        self.can_suggest || (self.status() == Status::Open && self.offer_error.is_none())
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

    /// The proof at `at` in the list, as a header names it: its spec, and
    /// which of that spec's proofs it is when there are several.
    fn proof_name(&self, at: usize) -> Option<String> {
        let proof = self.proofs.get(at)?;
        let same = |other: &&Proof| other.spec == proof.spec;
        let of = self.proofs.iter().filter(same).count();
        let nth = self.proofs[..at].iter().filter(same).count() + 1;
        Some(match of {
            1 => proof.spec.clone(),
            _ => format!("{} ({nth} of {of})", proof.spec),
        })
    }

    /// The name of the proof that the place `within` is in.
    pub fn proof_around(&self, within: Span) -> Option<String> {
        let around =
            |proof: &Proof| proof.span.start <= within.start && within.end <= proof.span.end;
        self.proof_name(self.proofs.iter().position(around)?)
    }

    /// The completed proofs: for each, its name, where it is and what the
    /// checker says of its spec. The checker lists a spec once for each
    /// proof it completed, and says which.
    pub fn proved(&self) -> Vec<(String, Option<Span>, &Spec)> {
        let specs = self.specs.iter().map(|spec| {
            let name = spec.proof_span.and_then(|span| self.proof_around(span));
            // A spec the reply gives no proof for has its name alone.
            match name {
                Some(name) => (name, spec.proof_span, spec),
                None => (spec.name.clone(), spec.spec_span, spec),
            }
        });
        specs.collect()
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

    /// The same for one proof of the spec, named as `Reply::proved` names
    /// it: which of several proofs it is comes after the heading.
    pub fn heading_as(&self, proof: &str) -> String {
        match proof.strip_prefix(self.name.as_str()) {
            Some(which) => format!("{}{which}", self.heading()),
            None => self.heading(),
        }
    }
}
