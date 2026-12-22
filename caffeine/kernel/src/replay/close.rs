//! Independent ground refutation of typed source obligations.
mod inspect;
mod notes;
#[cfg(test)]
mod tests;
mod witness;

pub(crate) use inspect::collect_cases;

use super::Context;
use crate::core::{Locals, Term, Unfolder, ground};
use crate::syntax::{Error, Proof, ProofKind, Use};
use crate::{GroundAssignment, Names, Result};
use std::collections::BTreeMap;

type Limited<T> = std::result::Result<T, &'static str>;

struct Base {
    hypotheses: BTreeMap<String, Term>,
    goal: Term,
}

pub(super) enum Outcome {
    Checked(Names),
    Open(Open),
}

pub(super) struct Open {
    pub message: String,
    pub assignment: Option<GroundAssignment>,
}

impl Open {
    fn message(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
            assignment: None,
        }
    }

    fn ground(failure: ground::Failure) -> Self {
        let message = failure.message();
        let assignment = match failure {
            ground::Failure::Message(_) => None,
            ground::Failure::Assignment(assignment) => Some(assignment),
        };
        Self {
            message,
            assignment,
        }
    }
}

enum Detail<'a> {
    Unfold(&'a str, &'a Term),
    Use(&'a Use, &'a Instance, &'a Locals),
}

struct Instance {
    arguments: Vec<Term>,
    facts: Vec<Term>,
}

impl Context<'_> {
    pub(super) fn close_outcome(&self, proof: &Proof, goal: &Term) -> Result<Outcome> {
        self.evaluate_close(proof, goal, |_| {})
            .map(|(_, status)| status)
    }

    fn evaluate_close(
        &self,
        proof: &Proof,
        goal: &Term,
        mut observe: impl FnMut(Detail<'_>),
    ) -> Result<(Option<Base>, Outcome)> {
        let ProofKind::Close { uses, complete } = &proof.kind else {
            return Err(proof.pos.error("expected a close proof"));
        };
        let mut unfold = self.theory.env.unfolder();
        let base = match self.prepare_close(goal, &mut unfold, &mut observe) {
            Ok(base) => base,
            Err(reason) => return Ok((None, Outcome::Open(Open::message(reason)))),
        };
        let outcome = match self.try_close(&base, &mut unfold, uses, *complete, observe)? {
            Outcome::Open(mut open) => {
                open.message = base.explain_open(open.message);
                Outcome::Open(open)
            }
            checked => checked,
        };
        Ok((Some(base), outcome))
    }

    fn prepare_close(
        &self,
        goal: &Term,
        unfold: &mut Unfolder<'_>,
        mut observe: impl FnMut(Detail<'_>),
    ) -> Limited<Base> {
        let goal = unfold.reduce(goal, |term| observe(Detail::Unfold("goal", term)))?;
        let mut hypotheses = BTreeMap::new();
        for (label, value) in &self.proofs {
            let reduced = unfold.reduce(value, |term| observe(Detail::Unfold(label, term)))?;
            hypotheses.insert(label.clone(), reduced);
        }
        Ok(Base { hypotheses, goal })
    }

    fn try_close(
        &self,
        base: &Base,
        unfold: &mut Unfolder<'_>,
        uses: &[Use],
        complete: bool,
        mut observe: impl FnMut(Detail<'_>),
    ) -> Result<Outcome> {
        let mut scope = self.clone();
        let mut facts: Vec<_> = base
            .hypotheses
            .values()
            .filter(|formula| !formula.has_quantifier())
            .cloned()
            .collect();
        let mut used = Names::new();
        for item in uses {
            match scope.use_fact(item, base, unfold, &mut used, |term| {
                observe(Detail::Unfold(&item.name, term))
            }) {
                Ok(instance) => {
                    observe(Detail::Use(item, &instance, &scope.locals));
                    facts.extend(instance.facts);
                }
                Err(UseError::Malformed(err)) => return Err(err),
                Err(UseError::Limited(reason)) => return Ok(Outcome::Open(Open::message(reason))),
            }
        }
        if let Some(reason) = notes::goal_blocker(&base.goal, complete) {
            return Ok(Outcome::Open(Open::message(reason)));
        }
        // CLOSE-REFUTE. The only premises are ground context facts and checked
        // source instances. Neither pending universals nor solver records enter here.
        match ground::refute(&self.theory.env, &facts, &base.goal) {
            Ok(()) => Ok(Outcome::Checked(used)),
            Err(failure) => Ok(Outcome::Open(Open::ground(failure))),
        }
    }

    fn use_fact(
        &mut self,
        item: &Use,
        base: &Base,
        unfold: &mut Unfolder<'_>,
        used: &mut Names,
        mut step: impl FnMut(&Term),
    ) -> std::result::Result<Instance, UseError> {
        let formula = if let Some(formula) = base.hypotheses.get(&item.name) {
            formula.clone()
        } else if let Some(fact) = self.theory.facts.get(&item.name) {
            used.insert(item.name.clone());
            unfold
                .reduce(&fact.statement, &mut step)
                .map_err(UseError::Limited)?
        } else {
            return Err(item
                .pos
                .error(format!("unknown fact '{}'", item.name))
                .into());
        };
        let (formula, arguments) = self.specialize_use(item, formula, unfold, step)?;
        let facts = witness::introduce(self, item, formula)?;
        Ok(Instance { arguments, facts })
    }

    // CLOSE-USE specializes an available source fact with well-sorted terms.
    fn specialize_use(
        &self,
        item: &Use,
        mut formula: Term,
        unfold: &mut Unfolder<'_>,
        mut step: impl FnMut(&Term),
    ) -> std::result::Result<(Term, Vec<Term>), UseError> {
        let mut arguments = Vec::new();
        for arg in &item.args {
            let sort = formula.as_forall().ok_or_else(|| {
                item.pos
                    .error(format!("too many arguments for '{}'", item.name))
            })?;
            let actual = self.theory.env.lower(arg, &self.locals, item.pos)?;
            if actual.sort() != sort {
                return Err(item
                    .pos
                    .error(format!(
                        "'{}' expects sort {sort}, found {} for {actual}",
                        item.name,
                        actual.sort()
                    ))
                    .into());
            }
            if actual.has_quantifier() {
                return Err(item.pos.error("use arguments must be ground terms").into());
            }
            arguments.push(actual.clone());
            let actual = unfold
                .reduce(&actual, &mut step)
                .map_err(UseError::Limited)?;
            if actual.has_quantifier() {
                return Err(item.pos.error("use arguments must be ground terms").into());
            }
            formula = unfold
                .reduce(&formula.instantiate(&actual), &mut step)
                .map_err(UseError::Limited)?;
        }
        if formula.as_forall().is_some() {
            return Err(item
                .pos
                .error(format!("instantiate every outer binder of '{}'", item.name))
                .into());
        }
        Ok((formula, arguments))
    }
}

enum UseError {
    Malformed(Error),
    Limited(&'static str),
}

impl From<Error> for UseError {
    fn from(error: Error) -> Self {
        Self::Malformed(error)
    }
}
