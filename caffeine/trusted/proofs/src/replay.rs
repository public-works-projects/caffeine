//! R-STEPS-10/16. [Gentzen1935I] Gentzen, Untersuchungen über das logische
//! Schließen, §II.2.21, pp. 185–186. Each goal records its own introduction
//! edge. Every implication use cites evidence in one scope.
mod blocks;
mod branches;
pub use blocks::{Arm, Block, Branch};
pub use branches::Note;
mod again;
mod book;
mod cite;
pub use book::{Book, Definition, Meaning};
mod conditional;
mod context;
mod gap;
mod iff;
mod index;
mod judge;
mod names;
mod numbers;
mod own;
pub use own::Awaited;
mod rows;
mod select;
pub use rows::{Fact, Goal, Notice, Origin, Scope};
#[cfg(test)]
mod tests;
mod tree;
use crate::guard::{Guard, Need};
use crate::program::Uses;
use crate::standing::Standing;
use caffeine_language::check::{Signature, arity};
use caffeine_language::forms::Forms;
use caffeine_language::syntax::{Atom, Formula, Line, Parameter, Spec, Term};
use caffeine_language::types::Word;
use caffeine_language::{Diagnostic, Result, Span, fail};
use caffeine_propagator::Approval;
use conditional::Grouped;
pub use context::{Witness, ids};
use context::{discharge_at, rows};
use judge::TOO_MUCH;
use select::Citation;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

pub struct Proof<'a> {
    pub name: &'a str,
    pub span: Span,
    pub facts: Vec<Fact<'a>>,
    index: index::Index<'a>,
    private_count: usize,
    conditionals: BTreeMap<(usize, Grouped<'a>, Vec<usize>), usize>,
    pub offers: crate::offers::Offers<'a>,
    pub close: Option<Span>,
    // Closed, with nothing wrong up to its last brace.
    pub checked: bool,
    /// What stopped it.
    pub error: Option<Diagnostic>,
    // The specs cited as rules.
    /// The other statements that its lines use. Only `instance` writes it.
    pub dependencies: BTreeSet<&'a str>,
    /// Those named in its text, and where first. Found without judging a line.
    pub named: BTreeMap<&'a str, Span>,
    /// What it may cite, and the statements proved together with it. Only in
    /// a file that is read twice.
    pub uses: Option<Uses<'a>>,
    pub awaited: Vec<Awaited<'a>>,
    pub scopes: Vec<Scope>,
    pub blocks: Vec<Block<'a>>,
    pub forms: Rc<Forms<'a>>,
    // The scopes whose headings give names, with those names.
    names: Vec<(usize, Vec<&'a str>)>,
    // Those that a `let` gives.
    lets: BTreeSet<&'a str>,
    active: usize,
    has_blocks: bool,
    pub goals: Vec<Goal<'a>>,
    // What is left for this proof.
    pub work: usize,
    // The same for messages that say what a block lacks.
    telling: usize,
    pub core: caffeine_propagator::Core<'a>,
    judged: usize,
}

impl<'a> Proof<'a> {
    /// The rows supposed at this scope, from outside inwards.
    pub fn suppositions(&self, scope: usize) -> Vec<usize> {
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
            error: None,
            dependencies: BTreeSet::new(),
            named: BTreeMap::new(),
            uses: None,
            awaited: vec![],
            active: 0,
            has_blocks: false,
            blocks: vec![],
            forms: Rc::clone(forms),
            names: vec![],
            lets: BTreeSet::new(),
            scopes: vec![Scope {
                frame: 0,
                arm: None,
                label: 0,
                context: BTreeMap::new(),
                parent: None,
                assumption: None,
                again: None,
                span: span.start..span.start,
            }],
            goals: vec![],
            work: caffeine_propagator::PROOF,
            telling: caffeine_propagator::PROOF / 2,
            core: caffeine_propagator::Core::new(forms),
            judged: 0,
        };
        proof.add_goals(0, statement);
        proof
    }

    fn charge(&mut self, units: usize, span: &Span) -> Result<()> {
        if units > self.work {
            return fail("unsupported", span.clone(), TOO_MUCH);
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
        self.on_paths(book, line, &span, fuel)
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
                // The rows of one proof are kept in memory.
                if self.facts.len() + self.goals.len() + self.scopes.len() > 65_536 {
                    return fail("unsupported", span.clone(), TOO_MUCH);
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
        caffeine_propagator::deaf::step(line.kind());
        match line {
            Line::Unpack(formula) => self.unpack(book, &formula, span),
            Line::Unrestrict(formula) => {
                let formula = book.signature.formula(&formula, &spec.params, span)?;
                self.lift(formula, span)
            }
            Line::Assume(head) => {
                let head = book.signature.formula(&head, &spec.params, span)?;
                self.open(head, span)
            }
            Line::By(formula, reason, reason_span) => {
                let formula = book.signature.formula(&formula, &spec.params, span)?;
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
            Line::Count(formula, counting, reason_span) => {
                let formula = book.signature.formula(&formula, &spec.params, span)?;
                let before = self.facts.len();
                let result = self.count(book, formula, &counting, span);
                for fact in &mut self.facts[before..] {
                    fact.reason_span = Some(reason_span.clone());
                }
                result
            }
            Line::Close => self.finish(&spec.statement, span),
        }
    }
}
