//! Independent ground refutation of typed source obligations.
mod inspect;
#[cfg(test)]
mod tests;
mod witness;

pub(crate) use inspect::collect_cases;

use super::Context;
use crate::core::{Term, Unfolder, ground};
use crate::syntax::{Error, Proof, ProofKind, Use};
use crate::{Names, Result};
use std::collections::BTreeMap;

type Limited<T> = std::result::Result<T, &'static str>;

struct Base {
    hypotheses: BTreeMap<String, Term>,
    goal: Term,
}

enum Outcome {
    Checked(Names),
    Open(String),
}

impl Context<'_> {
    pub(super) fn prove_close(&self, proof: &Proof, goal: &Term) -> Result<Names> {
        match self.evaluate_close(proof, goal, |_, _| {})?.1 {
            Outcome::Checked(used) => Ok(used),
            Outcome::Open(reason) => Err(proof.pos.error(format!("open goal: {reason}"))),
        }
    }

    fn evaluate_close(
        &self,
        proof: &Proof,
        goal: &Term,
        mut step: impl FnMut(&str, &Term),
    ) -> Result<(Option<Base>, Outcome)> {
        let ProofKind::Close { uses, complete } = &proof.kind else {
            return Err(proof.pos.error("expected a close proof"));
        };
        let mut unfold = self.theory.env.unfolder();
        let base = match self.prepare_close(goal, &mut unfold, &mut step) {
            Ok(base) => base,
            Err(reason) => return Ok((None, Outcome::Open(reason.into()))),
        };
        let outcome = self.try_close(&base, &mut unfold, uses, *complete, step)?;
        Ok((Some(base), outcome))
    }

    fn prepare_close(
        &self,
        goal: &Term,
        unfold: &mut Unfolder<'_>,
        mut step: impl FnMut(&str, &Term),
    ) -> Limited<Base> {
        let goal = unfold.reduce(goal, |term| step("goal", term))?;
        let mut hypotheses = BTreeMap::new();
        for (label, value) in &self.proofs {
            let reduced = unfold.reduce(&value.formula, |term| step(label, term))?;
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
        mut step: impl FnMut(&str, &Term),
    ) -> Result<Outcome> {
        let mut scope = self.clone();
        let mut facts = Vec::new();
        let mut used = Names::new();
        for (name, formula) in &base.hypotheses {
            if !formula.has_quantifier() {
                facts.push(formula.clone());
                used.extend(self.proofs[name].used.iter().cloned());
            }
        }
        for item in uses {
            match scope.use_fact(item, base, unfold, &mut used, |term| step(&item.name, term)) {
                Ok(instance) => facts.extend(instance),
                Err(UseError::Malformed(err)) => return Err(err),
                Err(UseError::Limited(reason)) => return Ok(Outcome::Open(reason.into())),
            }
        }
        if !complete {
            return Ok(Outcome::Open("missing close".into()));
        }
        // CLOSE-REFUTE. The only premises are ground context facts and checked
        // source instances. Neither pending universals nor solver records enter here.
        match ground::refute(&self.theory.env, &facts, &base.goal) {
            Ok(()) => Ok(Outcome::Checked(used)),
            Err(reason) => Ok(Outcome::Open(reason)),
        }
    }

    fn use_fact(
        &mut self,
        item: &Use,
        base: &Base,
        unfold: &mut Unfolder<'_>,
        used: &mut Names,
        mut step: impl FnMut(&Term),
    ) -> std::result::Result<Vec<Term>, UseError> {
        let formula = if let Some(formula) = base.hypotheses.get(&item.name) {
            used.extend(self.proofs[&item.name].used.iter().cloned());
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
        let formula = self.specialize_use(item, formula, unfold, step)?;
        witness::introduce(self, item, formula).map_err(Into::into)
    }

    // CLOSE-USE specializes an available source fact with well-sorted terms.
    fn specialize_use(
        &self,
        item: &Use,
        mut formula: Term,
        unfold: &mut Unfolder<'_>,
        mut step: impl FnMut(&Term),
    ) -> std::result::Result<Term, UseError> {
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
        Ok(formula)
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
