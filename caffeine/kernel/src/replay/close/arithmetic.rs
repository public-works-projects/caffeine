//! R-ARITH-01, AR-CLOSE. The certificate is checked under the same
//! premises and negated goal as the final ground refutation. A row can
//! never be published as a theorem or exported as an unconditional fact.
use super::{Context, Evidence, Instance, Term, UseError};
use crate::core::arithmetic::{Checker, Failure, Rule};
use crate::syntax::{ArithmeticRule as A, ArithmeticStep, Expr, Pos};
use std::collections::BTreeMap;

const MAX_STEPS: usize = 4096;
const MAX_REFERENCES: usize = 32768;

pub(super) fn whole_fact(instance: &Instance) -> Option<Term> {
    // The index counts use lines, not products of witness elimination.
    match instance.facts.as_slice() {
        [one] if !one.has_quantifier() => Some(one.clone()),
        _ => None,
    }
}

struct Rows<'a> {
    premises: &'a BTreeMap<String, Term>,
    applications: &'a [Option<Term>],
    negated_goal: Term,
    derived: BTreeMap<&'a str, Term>,
}

impl Rows<'_> {
    fn lookup(&self, reference: &str, pos: Pos) -> Result<&Term, UseError> {
        let row = if reference == "@goal" {
            Some(&self.negated_goal)
        } else if let Some(index) = reference.strip_prefix('@') {
            index
                .parse::<usize>()
                .ok()
                .and_then(|i| i.checked_sub(1))
                .and_then(|i| self.applications.get(i))
                .and_then(Option::as_ref)
        } else {
            self.derived
                .get(reference)
                .or_else(|| self.premises.get(reference))
        };
        // The budgeted normalizer checks groundness. Never traverse a whole premise per reference.
        row.ok_or_else(|| {
            pos.error(format!(
                "'{reference}' does not name one earlier ground fact in this case"
            ))
            .into()
        })
    }
}

pub(super) fn check(
    scope: &Context<'_>,
    goal: &Term,
    steps: &[ArithmeticStep],
    applications: &[Option<Term>],
    facts: &mut Vec<Term>,
    observe: &mut impl FnMut(Evidence<'_>),
) -> Result<(), UseError> {
    if steps.len() > MAX_STEPS {
        return Err(UseError::Limit);
    }
    let mut rows = Rows {
        premises: &scope.proofs,
        applications,
        negated_goal: goal
            .as_negation()
            .cloned()
            .unwrap_or_else(|| Term::negate(goal.clone())),
        derived: BTreeMap::new(),
    };
    let mut checker = Checker::default();
    let mut nodes = super::USE_NODES;
    let mut references = MAX_REFERENCES;
    for step in steps {
        let pos = step.pos;
        scope.fresh(&step.name, pos)?;
        if step.name.is_empty()
            || step.name.starts_with('@')
            || rows.derived.contains_key(step.name.as_str())
        {
            return Err(pos
                .error(format!(
                    "invalid or repeated arithmetic label '{}'",
                    step.name
                ))
                .into());
        }
        let value = scope.theory.formula(&step.conclusion, &scope.locals, pos)?;
        super::account(&value, &mut nodes)?;
        if value.has_quantifier() {
            return Err(pos.error("arithmetic conclusions must be ground").into());
        }
        let cost = match &step.rule {
            A::Lin(pairs) => pairs.len(),
            _ => 2,
        };
        references = references.checked_sub(cost).ok_or(UseError::Limit)?;
        verify(scope, &rows, &mut checker, step, &value, &mut nodes)?;
        observe(Evidence::Arithmetic(step, &value));
        rows.derived.insert(&step.name, value.clone());
        facts.push(value);
    }
    Ok(())
}

fn verify(
    scope: &Context<'_>,
    rows: &Rows<'_>,
    checker: &mut Checker,
    step: &ArithmeticStep,
    value: &Term,
    nodes: &mut usize,
) -> Result<(), UseError> {
    let pos = step.pos;
    let get = |name: &str| rows.lookup(name, pos);
    let mut factor = |expr: &Expr| -> Result<Term, UseError> {
        let term = scope.theory.env.lower(expr, &scope.locals, pos)?;
        super::account(&term, nodes)?;
        if term.sort() != "Int" || term.has_quantifier() {
            return Err(pos
                .error("arithmetic factors must be ground integer terms")
                .into());
        }
        Ok(term)
    };
    let multiplier;
    let rule = match &step.rule {
        A::Norm => Rule::Norm,
        A::Lin(inputs) => {
            let mut sum = Vec::with_capacity(inputs.len());
            for (weight, name) in inputs {
                sum.push((weight.as_str(), get(name)?));
            }
            Rule::Lin(sum)
        }
        A::Round(name, d) => Rule::Round(get(name)?, d),
        A::Product(a, b) => Rule::Product(get(a)?, get(b)?),
        A::Square(expr) => {
            multiplier = factor(expr)?;
            Rule::Square(&multiplier)
        }
        A::Scale(name, expr) => {
            multiplier = factor(expr)?;
            Rule::Scale(get(name)?, &multiplier)
        }
        A::Antisymm(a, b) => Rule::Antisymm(get(a)?, get(b)?),
    };
    checker.check(value, rule).map_err(|err| match err {
        Failure::Invalid(reason) => {
            UseError::Malformed(pos.error(format!("arith {}: {reason}", step.name)))
        }
        Failure::Limit => UseError::Limit,
    })
}
