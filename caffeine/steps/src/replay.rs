//! R-STEPS-01. [Gentzen1935I] Gentzen, Untersuchungen über das logische
//! Schließen, §II.2.21, pp. 185–186. Implication introduction discharges
//! the one local assumption. Elimination cites an admitted instance and
//! an earlier occurrence. No branch search or implicit applications.
use crate::check::{Signature, arity};
use crate::syntax::{Atom, Formula, Line, Spec, Term};
use crate::{Result, Span, fail};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub(crate) struct Book<'a> {
    pub signature: Signature<'a>,
    pub specs: BTreeMap<&'a str, Spec<'a>>,
    pub admitted: BTreeMap<&'a str, BTreeSet<&'a str>>,
}

pub(crate) struct Fact<'a> {
    pub formula: Formula<'a>,
    pub span: Span,
    pub origin: Origin<'a>,
}

pub(crate) enum Origin<'a> {
    Assume,
    Refl,
    Application {
        reason: Term<'a>,
        premises: Vec<usize>,
    },
    Implication {
        source: usize,
        premises: Vec<usize>,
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

    fn find_atom(&self, atom: &Atom) -> Option<usize> {
        self.facts
            .iter()
            .position(|fact| fact.formula.atom() == Some(atom))
    }

    pub fn step(
        &mut self,
        book: &Book<'a>,
        line: Line<'a>,
        span: Span,
        fuel: &mut usize,
    ) -> Result<()> {
        let spec = &book.specs[self.name];
        if let Formula::Implies(h, _) = &spec.statement
            && self.facts.is_empty()
        {
            if let Line::Assume(atom) = line {
                book.signature.atom(&atom, &spec.params, &span)?;
                if atom == *h {
                    self.facts.push(Fact {
                        formula: Formula::Atomic(atom),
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
            Line::Assume(_) if spec.goal().atom().is_none() => fail(
                "unsupported",
                span,
                "Steps supports only one assume per proof",
            ),
            Line::Assume(_) => fail("invalid", span, "There is no implication to open here"),
            Line::By(formula, reason) => self.derive(book, formula, reason, span, fuel),
            Line::Close => {
                if !self.facts.iter().any(|fact| &fact.formula == spec.goal()) {
                    return fail(
                        "open",
                        span,
                        format!("Still need {} before close", spec.goal()),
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
        formula: Formula<'a>,
        reason: Formula<'a>,
        span: Span,
        fuel: &mut usize,
    ) -> Result<()> {
        let locals = &book.specs[self.name].params;
        book.signature.formula(&formula, locals, &span)?;
        let Formula::Atomic(reason) = reason else {
            book.signature.formula(&reason, locals, &span)?;
            return self.eliminate(formula, &reason, span);
        };
        match reason {
            // R-STEPS-03. [PopescuRosu2015] Term-Generic Logic, §2.4.
            // Identity relates the value of each sorted term to itself.
            Atom::Predicate(Term {
                name: "refl",
                args: None,
            }) => {
                if !matches!(formula.atom(), Some(Atom::Equal(s, t)) if s == t) {
                    return fail(
                        "invalid",
                        span,
                        format!(
                            "refl requires the same term on both sides of `=`, found {formula}"
                        ),
                    );
                }
                self.facts.push(Fact {
                    formula,
                    span,
                    origin: Origin::Refl,
                });
                Ok(())
            }
            Atom::Predicate(rule) => self.apply(book, formula, rule, span, fuel),
            Atom::Equal(..) => {
                book.signature.atom(&reason, locals, &span)?;
                self.replace(formula, &reason, span)
            }
        }
    }

    // R-STEPS-05. [Gentzen1935I] §II.2.21, FB. The local implication
    // supplies the instance directly. Require at least one elimination.
    fn eliminate(&mut self, formula: Formula<'a>, reason: &Formula, span: Span) -> Result<()> {
        let Some(source) = self.facts.iter().position(|fact| fact.formula == *reason) else {
            return fail("open", span, format!("Still need {reason} before using it"));
        };
        if formula == *reason {
            return fail(
                "invalid",
                span,
                "Remove at least one condition from the cited implication",
            );
        }
        let premises = self.inputs(reason, &formula, reason, &span)?;
        self.facts.push(Fact {
            formula,
            span,
            origin: Origin::Implication { source, premises },
        });
        Ok(())
    }

    fn replace(&mut self, formula: Formula<'a>, reason: &Atom, span: Span) -> Result<()> {
        let Some(atom) = formula.atom() else {
            return fail(
                "unsupported",
                span,
                "Steps substitutes equals only in atoms",
            );
        };
        let Some(equation) = self.find_atom(reason) else {
            return fail("open", span, format!("Still need {reason} before using it"));
        };
        let input = self.facts.iter().position(|fact| {
            fact.formula.atom().is_some_and(|prior| {
                prior != reason && crate::replace::matches(prior, atom, reason)
            })
        });
        let Some(input) = input else {
            return fail(
                "open",
                span,
                format!("No earlier fact gives {atom} by substitution with {reason}"),
            );
        };
        self.facts.push(Fact {
            formula,
            span,
            origin: Origin::Substitution { input, equation },
        });
        Ok(())
    }

    fn apply(
        &mut self,
        book: &Book<'a>,
        formula: Formula<'a>,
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
        let instance = rule.statement.instantiate(&substitution, fuel, &span)?;
        let premises = self.inputs(&instance, &formula, &reason, &span)?;
        self.dependencies.extend(deps);
        self.facts.push(Fact {
            formula,
            span,
            origin: Origin::Application { reason, premises },
        });
        Ok(())
    }

    // R-STEPS-04. [Gentzen1935I] §II.2.21, repeated implication elimination.
    // Validate the requested suffix before looking up any of its conditions.
    fn inputs(
        &self,
        instance: &Formula,
        written: &Formula,
        reason: &impl std::fmt::Display,
        span: &Span,
    ) -> Result<Vec<usize>> {
        let mut rest = instance;
        let mut required = Vec::new();
        while rest != written {
            let Formula::Implies(h, tail) = rest else {
                let message = if written.atom().is_some() {
                    format!("{reason} concludes {rest}, not {written}")
                } else {
                    format!(
                        "Remove only leading conditions from {instance}. This cannot give {written}"
                    )
                };
                return fail("invalid", span.clone(), message);
            };
            required.push(h);
            rest = tail;
        }
        let mut inputs = Vec::new();
        for h in required {
            let Some(index) = self.find_atom(h) else {
                return fail("open", span.clone(), format!("{reason} needs {h}"));
            };
            inputs.push(index);
        }
        Ok(inputs)
    }
}
