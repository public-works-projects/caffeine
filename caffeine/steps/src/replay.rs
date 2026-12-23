//! R-STEPS-01. [Gentzen1935I] Gentzen, Untersuchungen über das logische
//! Schließen, §II.2.21, pp. 185–186. Implication introduction discharges
//! the one local assumption. Elimination cites an admitted instance and
//! an earlier occurrence. No branch search or implicit applications.
use crate::check::{Signature, arity};
use crate::syntax::{Atom, Line, Spec, Term};
use crate::{Result, Span, fail};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub(crate) struct Book<'a> {
    pub signature: Signature<'a>,
    pub specs: BTreeMap<&'a str, Spec<'a>>,
    pub admitted: BTreeMap<&'a str, BTreeSet<&'a str>>,
}

pub(crate) struct Fact<'a> {
    pub atom: Atom<'a>,
    pub span: Span,
    pub origin: Origin<'a>,
}

pub(crate) enum Origin<'a> {
    Assume,
    Refl,
    Application {
        reason: Term<'a>,
        premise: Option<usize>,
    },
    Substitution {
        input: usize,
        equation: usize,
    },
}

pub(crate) struct Proof<'a> {
    pub name: &'a str,
    pub span: Span,
    pub facts: Vec<Fact<'a>>,
    pub close: Option<Span>,
    pub dependencies: BTreeSet<&'a str>,
}

impl<'a> Proof<'a> {
    pub fn new(name: &'a str, span: Span) -> Self {
        Self {
            name,
            span,
            facts: Vec::new(),
            close: None,
            dependencies: BTreeSet::new(),
        }
    }

    fn find(&self, atom: &Atom) -> Option<usize> {
        self.facts.iter().position(|fact| fact.atom == *atom)
    }

    pub fn step(
        &mut self,
        book: &Book<'a>,
        line: Line<'a>,
        span: Span,
        fuel: &mut usize,
    ) -> Result<()> {
        let spec = &book.specs[self.name];
        if let Some(h) = &spec.premise
            && self.facts.is_empty()
        {
            if let Line::Assume(atom) = line {
                book.signature.atom(&atom, &spec.params, &span)?;
                if atom == *h {
                    self.facts.push(Fact {
                        atom,
                        span,
                        origin: Origin::Assume,
                    });
                    return Ok(());
                }
                return fail(
                    "invalid",
                    span,
                    format!("Expected `assume {h}`, found `assume {atom}`"),
                );
            }
            return fail(
                "open",
                span,
                format!("Open the implication with `assume {h}`"),
            );
        }
        match line {
            Line::Assume(_) => fail("invalid", span, "There is no implication to open here"),
            Line::By(atom, reason) => self.derive(book, atom, reason, span, fuel),
            Line::Close => {
                if self.find(&spec.conclusion).is_none() {
                    return fail(
                        "open",
                        span,
                        format!("Still need {} before close", spec.conclusion),
                    );
                }
                self.close = Some(span);
                Ok(())
            }
        }
    }

    fn derive(
        &mut self,
        book: &Book<'a>,
        atom: Atom<'a>,
        reason: Atom<'a>,
        span: Span,
        fuel: &mut usize,
    ) -> Result<()> {
        let locals = &book.specs[self.name].params;
        book.signature.atom(&atom, locals, &span)?;
        match reason {
            // R-STEPS-03. [PopescuRosu2015] Term-Generic Logic, §2.4.
            // Identity relates the value of each sorted term to itself.
            Atom::Predicate(Term {
                name: "refl",
                args: None,
            }) => {
                if !matches!(&atom, Atom::Equal(s, t) if s == t) {
                    return fail(
                        "invalid",
                        span,
                        format!("refl requires the same term on both sides of `=`, found {atom}"),
                    );
                }
                self.facts.push(Fact {
                    atom,
                    span,
                    origin: Origin::Refl,
                });
                Ok(())
            }
            Atom::Predicate(rule) => self.apply(book, atom, rule, span, fuel),
            Atom::Equal(..) => {
                book.signature.atom(&reason, locals, &span)?;
                self.replace(atom, &reason, span)
            }
        }
    }

    fn replace(&mut self, atom: Atom<'a>, reason: &Atom, span: Span) -> Result<()> {
        let Some(equation) = self.find(reason) else {
            return fail("open", span, format!("Still need {reason} before using it"));
        };
        let input = self.facts.iter().position(|fact| {
            fact.atom != *reason && crate::replace::matches(&fact.atom, &atom, reason)
        });
        let Some(input) = input else {
            return fail(
                "open",
                span,
                format!("No earlier fact gives {atom} by substitution with {reason}"),
            );
        };
        self.facts.push(Fact {
            atom,
            span,
            origin: Origin::Substitution { input, equation },
        });
        Ok(())
    }

    fn apply(
        &mut self,
        book: &Book<'a>,
        atom: Atom<'a>,
        reason: Term<'a>,
        span: Span,
        fuel: &mut usize,
    ) -> Result<()> {
        let locals = &book.specs[self.name].params;
        let Some(deps) = book.admitted.get(reason.name) else {
            return fail(
                "invalid",
                span,
                format!(
                    "No earlier postulate or completed proof named `{}`",
                    reason.name
                ),
            );
        };
        let rule = &book.specs[reason.name];
        let Some(args) = &reason.args else {
            return fail("invalid", span, "Write the rule arguments in parentheses");
        };
        arity(&reason, args.len(), rule.params.len(), &span)?;
        let mut substitution = BTreeMap::new();
        for (param, arg) in rule.params.iter().zip(args) {
            book.signature.check(arg, locals, Some(param.sort), &span)?;
            substitution.insert(param.name, arg);
        }
        let expected = rule.conclusion.instantiate(&substitution, fuel, &span)?;
        if atom != expected {
            return fail(
                "invalid",
                span,
                format!("{reason} concludes {expected}, not {atom}"),
            );
        }
        // R-STEPS-03. [PopescuRosu2015] §2.3, Lemma 2.7(2). For an
        // unconditional statement the instance itself is the conclusion.
        let premise = if let Some(h) = &rule.premise {
            let required = h.instantiate(&substitution, fuel, &span)?;
            let Some(input) = self.find(&required) else {
                return fail("open", span, format!("{reason} needs {required}"));
            };
            Some(input)
        } else {
            None
        };
        self.dependencies.extend(deps);
        self.facts.push(Fact {
            atom,
            span,
            origin: Origin::Application { reason, premise },
        });
        Ok(())
    }
}
