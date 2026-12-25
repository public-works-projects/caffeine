//! R-STEPS-10/16. [Gentzen1935I] Gentzen, Untersuchungen über das logische
//! Schließen, §II.2.21, pp. 185–186. Each goal records its own introduction
//! edge. Every implication use cites evidence in one scope.
mod blocks;
mod branches;
pub(crate) use blocks::{Arm, Block, Branch};
pub(crate) use branches::Note;
mod conditional;
mod context;
mod gap;
mod iff;
mod index;
mod judge;
mod names;
mod own;
pub(crate) use own::Awaited;
mod select;
#[cfg(test)]
mod tests;
mod tree;
use crate::check::{Signature, arity};
use crate::core::Approval;
use crate::forms::Forms;
use crate::guard::{Guard, Need};
use crate::program::Uses;
use crate::standing::Standing;
use crate::syntax::{Atom, Formula, Line, Parameter, Spec, Term};
use crate::{Result, Span, fail};
pub(crate) use context::{Witness, ids};
use context::{discharge_at, rows};
use select::Citation;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

#[derive(Default)]
pub(crate) struct Book<'a> {
    pub signature: Signature<'a>,
    pub specs: BTreeMap<&'a str, Spec<'a>>,
    pub definitions: BTreeMap<&'a str, Definition<'a>>,
    pub standing: Standing<'a>,
    // The specs that the present proof may cite.
    pub offered: BTreeSet<&'a str>,
    /// Whether the file is read twice.
    pub twice: bool,
}

/// A checked definition: what its lines say of the inputs, as one rule.
pub(crate) struct Definition<'a> {
    pub params: Vec<Parameter<'a>>,
    pub says: Formula<'a>,
    pub span: Span,
}

impl Book<'_> {
    /// Whether the file has data types or definitions, or a proof that cites
    /// something further down. The words that come with them mean nothing
    /// special in any other file.
    pub fn defines(&self) -> bool {
        self.twice
    }

    /// Why the finder and the record leave such a file alone.
    pub fn beyond(&self) -> &'static str {
        match self.signature.forms.is_empty() && self.definitions.is_empty() {
            false => "has data types or definitions",
            true => "has a proof that cites a statement further down, or one without a proof",
        }
    }

    /// Where the rule or definition of this name is written.
    pub fn place_of(&self, name: &str) -> &Span {
        match self.definitions.get(name) {
            Some(definition) => &definition.span,
            None => &self.specs[name].span,
        }
    }
}

pub(crate) struct Fact<'a> {
    identity: bool,
    key: crate::key::Key<'a>,
    // The key that the judge would give it.
    same: crate::key::Key<'a>,
    directions: Vec<crate::key::Key<'a>>,
    iff_views: Vec<Formula<'a>>,
    // The instance of the named rule on this line, kept for `unrestrict`.
    rule: Option<Formula<'a>>,
    pub formula: Formula<'a>,
    pub span: Span,
    pub reason_span: Option<Span>,
    pub origin: Origin<'a>,
    pub scope: usize,
    pub support: Vec<usize>,
    cursor: usize,
    pub bindings: Vec<[usize; 2]>,
    pub discharged: Vec<usize>,
    pub notices: Vec<Notice>,
    /// For display: the row that says the reason, if the judge needed none
    /// because the reason is true by its form.
    pub said: Option<usize>,
}

pub(crate) enum Notice {
    Already(Vec<usize>),
    IdleCover {
        assumptions: Vec<usize>,
        witnesses: Vec<usize>,
    },
    /// A part of a value that may lack it.
    Unsure(String),
}

/// How a row came to be. What states something new carries the approval of
/// the judge. The others only suppose, split, or restate as an implication.
#[expect(dead_code, reason = "an approval is only held, never read")]
pub(crate) enum Origin<'a> {
    Conditional {
        body: usize,
        guards: Vec<usize>,
    },
    Part {
        source: usize,
        ordinal: usize,
    },
    Assume,
    Opened {
        source: usize,
        assumption: usize,
        approval: Approval,
    },
    Refl(Approval),
    Selected {
        reading: &'static str,
        citation: String,
        cited: Vec<Witness>,
        partners: Vec<Vec<Witness>>,
        approval: Approval,
    },
    Application {
        reason: Term<'a>,
        partners: Vec<Vec<Witness>>,
        approval: Approval,
    },
}

impl Fact<'_> {
    pub(crate) fn sources(&self) -> Vec<usize> {
        ids(&self.inputs())
    }
    pub(crate) fn shown_sources(&self) -> Vec<usize> {
        let mut sources = self.sources();
        if sources.is_empty() {
            sources.extend(self.said);
        }
        sources
    }
    fn inputs(&self) -> Vec<Witness> {
        use Origin::*;
        match &self.origin {
            Refl(_) | Assume => vec![],
            Conditional { body, guards } => vec![Witness {
                id: *body,
                under: guards.clone(),
            }],
            Selected {
                cited, partners, ..
            } => cited
                .iter()
                .chain(partners.iter().flatten())
                .cloned()
                .collect(),
            Part { source, .. } => rows(&[*source]),
            Opened {
                source, assumption, ..
            } => rows(&[*source, *assumption]),
            Application { partners, .. } => partners.iter().flatten().cloned().collect(),
        }
    }
}

pub(crate) struct Scope {
    pub frame: usize,
    pub arm: Option<Arm>,
    label: usize,
    context: BTreeMap<usize, usize>,
    pub parent: Option<usize>,
    pub assumption: Option<usize>,
    pub span: Span,
}

impl Scope {
    /// The rows that this scope supposes.
    pub(crate) fn guards(&self) -> Vec<usize> {
        match (&self.arm, self.assumption) {
            (Some(arm), _) => arm.guards.clone(),
            (None, Some(a)) => vec![a],
            (None, None) => vec![],
        }
    }
}

pub(crate) struct Goal<'a> {
    pub scope: usize,
    pub formula: Formula<'a>,
    pub opened: Option<usize>,
}

pub(crate) struct Proof<'a> {
    pub name: &'a str,
    pub span: Span,
    pub facts: Vec<Fact<'a>>,
    index: index::Index<'a>,
    private_count: usize,
    conditionals: BTreeMap<(usize, String, Vec<usize>), usize>,
    pub offers: crate::offers::Offers<'a>,
    pub close: Option<Span>,
    // Closed, with nothing wrong up to its last brace.
    pub checked: bool,
    // The specs cited as rules.
    /// The other statements that its lines use. Only `instance` writes it.
    pub dependencies: BTreeSet<&'a str>,
    /// Those named in its text, found without judging a line.
    pub named: BTreeSet<&'a str>,
    /// What it may cite, and the statements proved together with it. Only in
    /// a file that is read twice.
    pub uses: Option<Uses<'a>>,
    pub awaited: Vec<Awaited<'a>>,
    pub scopes: Vec<Scope>,
    pub blocks: Vec<Block<'a>>,
    pub forms: Rc<Forms<'a>>,
    // The scopes whose headings give names, with those names.
    names: Vec<(usize, Vec<&'a str>)>,
    active: usize,
    has_blocks: bool,
    pub goals: Vec<Goal<'a>>,
    pub(super) work: usize,
    pub(super) lifting: usize,
    pub(super) core: crate::core::Core<'a>,
    judged: usize,
    statement_bytes: usize,
}

impl<'a> Proof<'a> {
    /// The rows supposed at this scope, from outside inwards.
    pub(crate) fn suppositions(&self, scope: usize) -> Vec<usize> {
        let outer = self.scopes[scope].parent;
        let mut rows = outer.map_or_else(Vec::new, |outer| self.suppositions(outer));
        rows.extend(self.scopes[scope].guards());
        rows
    }

    pub fn new(name: &'a str, span: Span, statement: &Formula<'a>, forms: &Rc<Forms<'a>>) -> Self {
        let mut proof = Self {
            name,
            span: span.clone(),
            facts: vec![],
            index: Default::default(),
            private_count: 0,
            conditionals: BTreeMap::new(),
            offers: Default::default(),
            close: None,
            checked: false,
            dependencies: BTreeSet::new(),
            named: BTreeSet::new(),
            uses: None,
            awaited: vec![],
            active: 0,
            has_blocks: false,
            blocks: vec![],
            forms: Rc::clone(forms),
            names: vec![],
            scopes: vec![Scope {
                frame: 0,
                arm: None,
                label: 0,
                context: BTreeMap::new(),
                parent: None,
                assumption: None,
                span: span.start..span.start,
            }],
            goals: vec![],
            work: 1_048_576,
            lifting: 1_048_576,
            core: crate::core::Core::new(forms),
            judged: 0,
            statement_bytes: statement.to_string().len(),
        };
        proof.add_goals(0, statement);
        proof
    }

    fn charge(&mut self, units: usize, span: &Span) -> Result<()> {
        if units > self.work {
            return fail(
                "unsupported",
                span.clone(),
                "Steps proof tree work limit exceeded",
            );
        }
        self.work -= units;
        Ok(())
    }

    // One atomic source transition, including all placements and projections.
    pub fn step(
        &mut self,
        book: &Book<'a>,
        line: Line<'a>,
        span: Span,
        fuel: &mut usize,
    ) -> Result<()> {
        self.atomic(&span, |proof| proof.transition(book, line, &span, fuel))
    }

    fn atomic(
        &mut self,
        span: &Span,
        transition: impl FnOnce(&mut Self) -> Result<()>,
    ) -> Result<()> {
        let active = self.active;
        let blocks = self.has_blocks;
        let private_count = self.private_count;
        let before = self.facts.len();
        let scopes = self.scopes.len();
        let goals = self.goals.len();
        let deps = self.dependencies.clone();
        let result = transition(self)
            .and_then(|_| self.expand(before, scopes, span))
            .and_then(|_| self.publish_conditionals(before, span))
            .and_then(|_| {
                // Bound every possible cursor projection, including open proofs.
                let cost = self
                    .statement_bytes
                    .saturating_mul(self.facts.len() - self.private_count);
                if cost > 1_048_576
                    || self.facts.len() + self.goals.len() + self.scopes.len() > 65_536
                {
                    return fail(
                        "unsupported",
                        span.clone(),
                        "Steps proof tree display limit exceeded",
                    );
                }
                Ok(())
            });
        if result.is_err() {
            self.active = active;
            self.has_blocks = blocks;
            self.private_count = private_count;
            self.conditionals.retain(|_, id| *id < before);
            self.dependencies = deps;
            self.truncate_facts(before);
            self.scopes.truncate(scopes);
            self.goals.truncate(goals);
            for g in &mut self.goals {
                if g.opened.is_some_and(|s| s >= scopes) {
                    g.opened = None
                }
            }
        }
        result
    }

    fn transition(
        &mut self,
        book: &Book<'a>,
        line: Line<'a>,
        span: &Span,
        fuel: &mut usize,
    ) -> Result<()> {
        let spec = &book.specs[self.name];
        #[cfg(test)]
        crate::core::deaf::step(line.kind());
        match line {
            Line::Unpack(formula) => self.unpack(book, formula, span),
            Line::Unrestrict(formula) => {
                book.signature.formula(&formula, &spec.params, span)?;
                self.lift(formula, span)
            }
            Line::Assume(head) => {
                book.signature.formula(&head, &spec.params, span)?;
                self.open(head, span)
            }
            Line::By(formula, reason, reason_span) => {
                book.signature.formula(&formula, &spec.params, span)?;
                let before = self.facts.len();
                let needs = self.unsure(book, &formula, &reason);
                let result = self.derive(book, formula, reason, span, fuel);
                if result.is_ok() {
                    self.note_unsure(needs, before);
                }
                for fact in &mut self.facts[before..] {
                    fact.reason_span = Some(reason_span.clone());
                }
                result.map_err(|mut error| {
                    if error.status == "open"
                        && self.facts.is_empty()
                        && let Formula::Implies(h, _) = &spec.statement
                        && spec.statement.lem_pivot().is_none()
                    {
                        error.message += &format!("; try `assume {h}`");
                    }
                    error
                })
            }
            Line::Close => {
                self.settle_uses(book);
                self.finish(&spec.statement, span)
            }
        }
    }

    fn derive(
        &mut self,
        book: &Book<'a>,
        formula: Formula<'a>,
        reason: Formula<'a>,
        span: &Span,
        fuel: &mut usize,
    ) -> Result<()> {
        match reason {
            Formula::Atomic(Atom::Predicate(Term {
                name: "refl",
                args: None,
                ..
            })) => {
                let approval = match formula.atom() {
                    Some(Atom::Equal(..)) => self.confirm(&[], &formula, span)?,
                    _ => None,
                };
                let Some(approval) = approval else {
                    return fail(
                        "invalid",
                        span.clone(),
                        format!(
                            "refl requires the same term on both sides of `=`, found {formula}"
                        ),
                    );
                };
                self.record(self.active, formula, Origin::Refl(approval), span)
            }
            Formula::Atomic(Atom::Predicate(rule))
                if self.uses.as_ref().is_some_and(|uses| {
                    rule.name == self.name || uses.ways.contains_key(rule.name)
                }) =>
            {
                let (says, instance) = self.itself(book, &rule, span, fuel)?;
                self.select(formula, instance, None, Citation::Own(rule, says), span)
            }
            Formula::Atomic(Atom::Predicate(rule))
                if !book.signature.symbols.contains_key(rule.name) =>
            {
                let instance = self.specialize(book, &rule, span, fuel)?;
                self.select(formula, instance, None, Citation::Rule(rule), span)
            }
            Formula::Atomic(Atom::Predicate(call))
                if book.signature.symbols[call.name].output.is_some() && book.defines() =>
            {
                let says = self.defined(book, &call, span, fuel)?;
                self.select(formula, says, None, Citation::Definition(call), span)
            }
            reason => {
                book.signature
                    .formula(&reason, &book.specs[self.name].params, span)?;
                let mut calls = vec![];
                reason.predicates(&mut calls);
                calls.retain(|call| book.definitions.contains_key(call.name));
                calls.sort_unstable();
                calls.dedup();
                let says = calls
                    .iter()
                    .map(|call| self.defined(book, call, span, fuel));
                let mut says = says.collect::<Result<Vec<_>>>()?;
                let citation = match &reason {
                    Formula::Atomic(Atom::Predicate(call)) if !says.is_empty() => {
                        Citation::Definition(call.clone())
                    }
                    _ => Citation::Local,
                };
                let says = match says.len() {
                    0 | 1 => says.pop(),
                    _ => Some(Formula::And(says)),
                };
                self.select(formula, reason, says, citation, span)
            }
        }
    }

    // The lines of a definition at these values.
    fn defined(
        &self,
        book: &Book<'a>,
        call: &Term<'a>,
        span: &Span,
        fuel: &mut usize,
    ) -> Result<Formula<'a>> {
        let name = call.name;
        let Some(definition) = book.definitions.get(name) else {
            let message = match self.forms.named(name) {
                Some(_) => format!("`{name}` is a form. It is no reason"),
                None => format!("`{name}` has no definition"),
            };
            return fail("invalid", span.clone(), message);
        };
        let args = call.args.as_deref().unwrap_or_default();
        arity(call, args.len(), definition.params.len(), span)?;
        let locals = &book.specs[self.name].params;
        let mut values = BTreeMap::new();
        for (param, arg) in definition.params.iter().zip(args) {
            book.signature.check(arg, locals, Some(param.sort), span)?;
            values.insert(param.name, arg);
        }
        definition.says.instantiate(&values, fuel, span)
    }

    fn specialize(
        &mut self,
        book: &Book<'a>,
        reason: &Term<'a>,
        span: &Span,
        fuel: &mut usize,
    ) -> Result<Formula<'a>> {
        if let Some(uses) = &self.uses
            && book.specs.contains_key(reason.name)
        {
            // A name that the first reading did not see is never used.
            let refusal = match uses.cited.get(reason.name) {
                Some(refusal) => refusal.clone(),
                None => Some(format!("Write `{}` directly after `by`", reason.name)),
            };
            if let Some(message) = refusal {
                return fail("invalid", span.clone(), message);
            }
            return self.instance(book, reason, span, fuel);
        }
        let known = book.standing.postulated(reason.name) || book.standing.proved(reason.name);
        if known && !book.offered.contains(reason.name) {
            let (own, name) = (self.name, reason.name);
            let mut message = format!("`{own}` cannot be used in a proof of `{own}`");
            if name != own {
                message = format!("`{name}` rests on `{own}`. {message}");
            }
            return fail("invalid", span.clone(), message);
        }
        if !known {
            return fail(
                "invalid",
                span.clone(),
                format!(
                    "No earlier postulate or completed proof named `{}`",
                    reason.name
                ),
            );
        }
        self.instance(book, reason, span, fuel)
    }

    // What a statement says at the values given to it. No line can use a
    // statement without this, so here it is recorded.
    fn instance(
        &mut self,
        book: &Book<'a>,
        reason: &Term<'a>,
        span: &Span,
        fuel: &mut usize,
    ) -> Result<Formula<'a>> {
        let locals = &book.specs[self.name].params;
        let rule = &book.specs[reason.name];
        if rule.name != self.name {
            self.dependencies.insert(rule.name);
        }
        let Some(args) = &reason.args else {
            return fail(
                "invalid",
                span.clone(),
                "Write the rule arguments in parentheses",
            );
        };
        arity(reason, args.len(), rule.params.len(), span)?;
        let mut substitution = BTreeMap::new();
        for (param, arg) in rule.params.iter().zip(args) {
            book.signature.check(arg, locals, Some(param.sort), span)?;
            substitution.insert(param.name, arg);
        }
        rule.statement.instantiate(&substitution, fuel, span)
    }
}
