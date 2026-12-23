//! R-STEPS-01. [Gentzen1935I] Gentzen, Untersuchungen über das logische
//! Schließen, §II.2.21, pp. 185–186. Implication introduction discharges
//! the one local assumption. Elimination cites an admitted instance and
//! an earlier occurrence. No branch search or implicit applications.
use crate::check::{Signature, arity};
use crate::syntax::{Line, Spec, Term};
use crate::{Result, Span, fail};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub(crate) struct Book<'a> {
    pub signature: Signature<'a>,
    pub specs: BTreeMap<&'a str, Spec<'a>>,
    pub admitted: BTreeMap<&'a str, BTreeSet<&'a str>>,
}

pub(crate) struct Fact<'a> {
    pub atom: Term<'a>,
    pub span: Span,
    pub application: Option<Application<'a>>,
}

pub(crate) struct Application<'a> {
    pub reason: Term<'a>,
    pub input: usize,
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

    fn find(&self, atom: &Term) -> Option<usize> {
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
                book.signature.check(&atom, &spec.params, None, &span)?;
                if atom == *h {
                    self.facts.push(Fact {
                        atom,
                        span,
                        application: None,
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
            Line::By(atom, reason) => self.apply(book, atom, reason, span, fuel),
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

    fn apply(
        &mut self,
        book: &Book<'a>,
        atom: Term<'a>,
        reason: Term<'a>,
        span: Span,
        fuel: &mut usize,
    ) -> Result<()> {
        let locals = &book.specs[self.name].params;
        book.signature.check(&atom, locals, None, &span)?;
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
        let Some(premise) = &rule.premise else {
            return fail(
                "unsupported",
                span,
                "Steps requires a rule with one premise",
            );
        };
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
        let required = premise.instantiate(&substitution, fuel, &span)?;
        let Some(input) = self.find(&required) else {
            return fail("open", span, format!("{reason} needs {required}"));
        };
        self.dependencies.extend(deps);
        self.facts.push(Fact {
            atom,
            span,
            application: Some(Application { reason, input }),
        });
        Ok(())
    }
}
