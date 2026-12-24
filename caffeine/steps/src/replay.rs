//! R-STEPS-10/16. [Gentzen1935I] Gentzen, Untersuchungen über das logische
//! Schließen, §II.2.21, pp. 185–186. Each goal records its own introduction
//! edge. Every implication use cites evidence in one scope.
mod demand;
mod iff;
mod partner;
mod placement;
mod select;
mod tree;
use crate::check::{Signature, arity};
use crate::syntax::{Atom, Formula, Line, Spec, Term};
use crate::{Result, Span, fail};
use placement::Citation;
use std::collections::{BTreeMap, BTreeSet};

type Plans<'a> = Vec<(usize, Origin<'a>)>;

#[derive(Default)]
pub(crate) struct Book<'a> {
    pub signature: Signature<'a>,
    pub specs: BTreeMap<&'a str, Spec<'a>>,
    pub admitted: BTreeMap<&'a str, BTreeSet<&'a str>>,
}

pub(crate) struct Fact<'a> {
    key: crate::key::Key<'a>,
    directions: Vec<crate::key::Key<'a>>,
    pub formula: Formula<'a>,
    pub span: Span,
    pub origin: Origin<'a>,
    pub scope: usize,
    pub support: Vec<usize>,
    cursor: usize,
}

pub(crate) struct Premise<'a> {
    pub needed: std::rc::Rc<Formula<'a>>,
    pub witnesses: Vec<usize>,
}

pub(crate) enum Origin<'a> {
    Part {
        source: usize,
        ordinal: usize,
    },
    IffDirection {
        source: usize,
        reverse: bool,
    },
    Assume,
    Opened {
        source: usize,
        assumption: usize,
    },
    Refl,
    Selected {
        reading: &'static str,
        citation: String,
        cited: Vec<usize>,
        partners: Vec<Vec<usize>>,
    },
    Clash {
        pivot: Formula<'a>,
        witnesses: Vec<usize>,
        split: usize,
    },
    Application {
        reason: Term<'a>,
        premises: Vec<Premise<'a>>,
    },
    Implication {
        citation: String,
        residual: bool,
        via: Vec<usize>,
        source: usize,
        premises: Vec<Premise<'a>>,
    },
    Substitution {
        input: usize,
        equation: usize,
    },
    Equivalence {
        input: usize,
        equivalence: usize,
    },
}

impl Fact<'_> {
    pub(crate) fn sources(&self) -> Vec<usize> {
        use Origin::*;
        match &self.origin {
            Refl | Assume => vec![],
            Selected {
                cited, partners, ..
            } => cited
                .iter()
                .chain(partners.iter().flatten())
                .copied()
                .collect(),
            Clash { witnesses, .. } => witnesses.clone(),
            Part { source, .. } | IffDirection { source, .. } => vec![*source],
            Opened { source, assumption } => vec![*source, *assumption],
            Substitution { input, equation } => vec![*input, *equation],
            Equivalence { input, equivalence } => vec![*input, *equivalence],
            Application { premises, .. } | Implication { premises, .. } => {
                let mut ids: Vec<_> = premises
                    .iter()
                    .flat_map(|p| p.witnesses.iter().copied())
                    .collect();
                if let Implication { source, via, .. } = &self.origin {
                    ids.push(*source);
                    ids.extend(via)
                }
                ids
            }
        }
    }
}

pub(crate) struct Scope {
    pub parent: Option<usize>,
    pub assumption: Option<usize>,
    pub span: Span,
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
    pub close: Option<Span>,
    pub dependencies: BTreeSet<&'a str>,
    pub scopes: Vec<Scope>,
    pub goals: Vec<Goal<'a>>,
    pub(super) work: usize,
}

impl<'a> Proof<'a> {
    pub fn new(name: &'a str, span: Span, statement: &Formula<'a>) -> Self {
        let mut proof = Self {
            name,
            span: span.clone(),
            facts: vec![],
            close: None,
            dependencies: BTreeSet::new(),
            scopes: vec![Scope {
                parent: None,
                assumption: None,
                span: span.start..span.start,
            }],
            goals: vec![],
            work: 1_048_576,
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
        let before = self.facts.len();
        let scopes = self.scopes.len();
        let goals = self.goals.len();
        let deps = self.dependencies.clone();
        let result = self
            .transition(book, line, &span, fuel)
            .and_then(|_| self.expand(before, scopes, &span))
            .and_then(|_| {
                // Bound every possible cursor projection, including open proofs.
                let cost = book.specs[self.name]
                    .statement_span
                    .len()
                    .saturating_mul(self.facts.len());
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
            self.dependencies = deps;
            self.facts.truncate(before);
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
        match line {
            Line::Assume(head) => {
                book.signature.formula(&head, &spec.params, span)?;
                self.open(head, span)
            }
            Line::By(formula, reason) => {
                book.signature.formula(&formula, &spec.params, span)?;
                let result = self.derive(book, formula, reason, span, fuel);
                result.map_err(|mut error| {
                    if error.status == "open"
                        && self.facts.is_empty()
                        && let Formula::Implies(h, _) = &spec.statement
                    {
                        error.message += &format!("; try `assume {h}`");
                    }
                    error
                })
            }
            Line::Lem(formula, pivot) => {
                book.signature.formula(&formula, &spec.params, span)?;
                book.signature.formula(&pivot, &spec.params, span)?;
                let label = format!("lem({pivot})");
                let split = Formula::Or(vec![pivot.clone(), Formula::Not(Box::new(pivot))]);
                self.select(formula, split, Some(label), span)
            }
            Line::Clash(pivot) => {
                book.signature.formula(&pivot, &spec.params, span)?;
                self.place_clash(pivot, span)
            }
            Line::Close => self.finish(span),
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
            })) => {
                if !matches!(formula.atom(), Some(Atom::Equal(s,t)) if s == t) {
                    return fail(
                        "invalid",
                        span.clone(),
                        format!(
                            "refl requires the same term on both sides of `=`, found {formula}"
                        ),
                    );
                }
                self.record(0, formula, Origin::Refl, span)
            }
            Formula::Atomic(Atom::Predicate(rule))
                if !book.signature.symbols.contains_key(rule.name) =>
            {
                let instance = self.specialize(book, &rule, span, fuel)?;
                let plans = self.applications(&formula, &instance, Citation::Rule(rule), span)?;
                for (scope, origin) in plans {
                    self.record(scope, formula.clone(), origin, span)?;
                }
                Ok(())
            }
            reason => {
                book.signature
                    .formula(&reason, &book.specs[self.name].params, span)?;
                self.select(formula, reason, None, span)
            }
        }
    }

    fn specialize(
        &mut self,
        book: &Book<'a>,
        reason: &Term<'a>,
        span: &Span,
        fuel: &mut usize,
    ) -> Result<Formula<'a>> {
        let locals = &book.specs[self.name].params;
        let Some(deps) = book.admitted.get(reason.name) else {
            return fail(
                "invalid",
                span.clone(),
                format!(
                    "No earlier postulate or completed proof named `{}`",
                    reason.name
                ),
            );
        };
        let rule = &book.specs[reason.name];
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
        let instance = rule.statement.instantiate(&substitution, fuel, span)?;
        self.dependencies.extend(deps);
        Ok(instance)
    }
}
