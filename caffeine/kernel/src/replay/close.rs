//! Independent ground refutation of typed source obligations.
mod arithmetic;
mod inspect;
mod notes;
#[cfg(test)]
mod tests;
mod witness;

pub(crate) use inspect::{collect_cases, collect_group_cases};

use super::Context;
use crate::core::{Locals, Term, ground};
use crate::syntax::{ArithmeticStep, Error, Proof, ProofKind, ProofLine, Use};
use crate::{GroundAssignment, Names, Result};

const USE_NODES: usize = 500_000;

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

    fn ground(failure: ground::Failure, last: Option<&ArithmeticStep>) -> Self {
        let mut message = failure.message();
        if let Some(last) = last {
            message.push_str(&format!(
                " The arithmetic steps through `arith {}` checked.",
                last.name
            ));
        }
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

enum Evidence<'a> {
    Application(&'a Use, &'a Instance, &'a Locals),
    Arithmetic(&'a ArithmeticStep, &'a Term),
}

struct Instance {
    arguments: Vec<Term>,
    facts: Vec<Term>,
}

impl Context<'_> {
    pub(super) fn close_outcome(&self, proof: &Proof, goal: &Term) -> Result<Outcome> {
        self.evaluate_close(proof, goal, |_| {})
    }

    fn evaluate_close(
        &self,
        proof: &Proof,
        goal: &Term,
        observe: impl FnMut(Evidence<'_>),
    ) -> Result<Outcome> {
        let ProofKind::Close { lines, complete } = &proof.kind else {
            return Err(proof.pos.error("expected a close proof"));
        };
        match self.try_close(goal, lines, *complete, observe)? {
            Outcome::Open(mut open) => {
                open.message = self.explain_open(open.message);
                Ok(Outcome::Open(open))
            }
            checked => Ok(checked),
        }
    }

    fn try_close(
        &self,
        goal: &Term,
        lines: &[ProofLine],
        complete: bool,
        mut observe: impl FnMut(Evidence<'_>),
    ) -> Result<Outcome> {
        let advisory = self.group.as_ref().is_some_and(|group| group.advisory());
        let mut replay = Replay::new(self, goal);
        for line in lines {
            let result = match line {
                ProofLine::Use(item) => replay.apply(item, &mut observe),
                // Termination search only collects calls. It must reach later
                // calls even if an arithmetic certificate is still incomplete.
                ProofLine::Arithmetic(_) if advisory => continue,
                ProofLine::Arithmetic(step) => replay.derive(step, &mut observe),
            };
            match result {
                Ok(()) => (),
                Err(UseError::Malformed(e)) => return Err(e),
                Err(UseError::Limit) => {
                    let message = match line {
                        ProofLine::Use(item) if advisory => return Err(item.pos.error(
                            "termination row extraction exceeded the use instantiation size or depth limit",
                        )),
                        ProofLine::Use(_) => "use instantiation size or depth limit exceeded",
                        ProofLine::Arithmetic(_) => "arithmetic certificate exceeds the checking budget",
                    };
                    return Ok(Outcome::Open(Open::message(message)));
                }
            }
        }
        if advisory {
            return Ok(Outcome::Open(Open::message("advisory call comparison")));
        }
        if let Some(reason) = notes::goal_blocker(goal, complete) {
            return Ok(Outcome::Open(Open::message(reason)));
        }
        // CLOSE-OPAQUE. Retain ranked applications and add only explicit instances.
        Ok(
            match ground::refute(&self.theory.env, &replay.facts, goal) {
                Ok(()) => Outcome::Checked(replay.used),
                Err(failure) => Outcome::Open(Open::ground(failure, replay.last)),
            },
        )
    }

    fn use_fact(
        &mut self,
        item: &Use,
        used: &mut Names,
        budget: &mut usize,
    ) -> std::result::Result<Instance, UseError> {
        let mut recursive = false;
        let formula = if let Some(formula) = self.proofs.get(&item.name) {
            formula.clone()
        } else if let Some(fact) = self.theory.facts.get(&item.name) {
            used.insert(item.name.clone());
            fact.statement.clone()
        } else if let Some(statement) = self.group.as_ref().and_then(|g| g.statement(&item.name)) {
            recursive = true;
            statement.clone()
        } else {
            return Err(item
                .pos
                .error(format!("unknown fact '{}'", item.name))
                .into());
        };
        account(&formula, budget)?;
        let (formula, arguments) = self.specialize_use(item, formula, budget)?;
        if recursive {
            self.group
                .as_ref()
                .expect("recursive application scope")
                .application(&item.name, &arguments, item.pos, false)?;
        }
        let facts = witness::introduce(self, item, formula)?;
        for fact in &facts {
            account(fact, budget)?;
        }
        Ok(Instance { arguments, facts })
    }

    // CLOSE-USE specializes an available source fact with well-sorted terms.
    fn specialize_use(
        &self,
        item: &Use,
        mut formula: Term,
        budget: &mut usize,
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
            account(&actual, budget)?;
            formula = formula.instantiate(&actual);
            account(&formula, budget)?;
            arguments.push(actual);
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

// R-TERM-04 TERM-PREFIX. Facts, witnesses, and application indices
// advance together. Each budget belongs to the entire proof path.
struct Replay<'a, 'p> {
    scope: Context<'a>,
    facts: Vec<Term>,
    used: Names,
    budget: usize,
    applications: Vec<Option<Term>>,
    arithmetic: arithmetic::Arithmetic,
    last: Option<&'p ArithmeticStep>,
}

impl<'a, 'p> Replay<'a, 'p> {
    fn new(cx: &Context<'a>, goal: &Term) -> Self {
        Self {
            scope: cx.clone(),
            facts: cx
                .proofs
                .values()
                .filter(|f| !f.has_quantifier())
                .cloned()
                .collect(),
            used: Names::new(),
            budget: USE_NODES,
            applications: Vec::new(),
            arithmetic: arithmetic::Arithmetic::new(goal),
            last: None,
        }
    }

    fn apply(
        &mut self,
        item: &Use,
        observe: &mut impl FnMut(Evidence<'_>),
    ) -> std::result::Result<(), UseError> {
        for name in &item.witnesses {
            if self.arithmetic.has_label(name) {
                return Err(item
                    .pos
                    .error(format!("'{name}' is already in scope, choose a fresh name"))
                    .into());
            }
        }
        let instance = self
            .scope
            .use_fact(item, &mut self.used, &mut self.budget)?;
        observe(Evidence::Application(item, &instance, &self.scope.locals));
        self.applications.push(arithmetic::whole_fact(&instance));
        self.facts.extend(instance.facts);
        Ok(())
    }

    fn derive(
        &mut self,
        step: &'p ArithmeticStep,
        observe: &mut impl FnMut(Evidence<'_>),
    ) -> std::result::Result<(), UseError> {
        let value = self
            .arithmetic
            .check(&self.scope, &self.applications, step)?;
        observe(Evidence::Arithmetic(step, &value));
        self.facts.push(value);
        self.last = Some(step);
        Ok(())
    }
}

fn account(term: &Term, remaining: &mut usize) -> std::result::Result<(), UseError> {
    if term.fits(0, remaining) {
        Ok(())
    } else {
        Err(UseError::Limit)
    }
}

enum UseError {
    Malformed(Error),
    Limit,
}

impl From<Error> for UseError {
    fn from(error: Error) -> Self {
        Self::Malformed(error)
    }
}
