//! Independent ground refutation of typed source obligations.
mod arithmetic;
mod descent;
mod guards;
mod inspect;
mod point;
mod state;

pub(crate) use point::scope_at;
use state::Replay;
mod notes;
#[cfg(test)]
mod tests;
mod witness;

pub(crate) use inspect::{collect_cases, collect_group_cases};

use super::Context;
use crate::core::{Locals, Term, ground};
use crate::syntax::{Applied, ArithmeticStep, Error, Pos, Proof, ProofKind, ProofLine, Use};
use crate::{GroundAssignment, Names, Result};

const USE_NODES: usize = 500_000;

// Branch guards and anonymous facts participate in ground checking but
// have no authored label. Reject direct AST references before a use or
// arithmetic step can give them a second, public name.
fn explicit_reference(name: &str, pos: Pos) -> Result<()> {
    if name.starts_with("$guard.") || name.starts_with("$fact.") {
        return Err(pos.error("an internal fact cannot be named in a proof step"));
    }
    Ok(())
}

pub(super) enum Outcome {
    Checked(Names),
    Open(Open),
}

pub(super) struct Open {
    pub message: String,
    decrease: Option<(Pos, Term, String)>,
    // The statement address survives a blocked prefix even when no
    // well-typed statement can be exported from that prefix.
    pub checkpoint: Option<(usize, crate::syntax::Pos, Option<Term>)>,
    // Resource exhaustion can stop before the pending check's location.
    interrupted_at: Option<Pos>,
    pub assignment: Option<GroundAssignment>,
}

impl Open {
    // The checker reports the obligation. The cursor separately marks
    // the transition where a resource limit interrupted that obligation.
    pub(super) fn goal_at(&self, result: Pos) -> Pos {
        if let Some((pos, _, _)) = self.decrease {
            return pos;
        }
        self.checkpoint.as_ref().map_or(result, |(_, pos, _)| *pos)
    }

    fn stopped_at(&self) -> Option<Pos> {
        self.interrupted_at
            .or_else(|| self.decrease.as_ref().map(|(pos, _, _)| *pos))
            .or_else(|| self.checkpoint.as_ref().map(|(_, pos, _)| *pos))
    }

    fn message(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
            assignment: None,
            checkpoint: None,
            decrease: None,
            interrupted_at: None,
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
            checkpoint: None,
            decrease: None,
            interrupted_at: None,
        }
    }
}

enum Evidence<'a> {
    Application(&'a Use, &'a Instance, &'a Locals),
    Arithmetic(&'a ArithmeticStep, &'a Term, bool),
    Statement(usize, &'a Term),
}

#[derive(Clone)]
struct Instance {
    arguments: Vec<Term>,
    facts: Vec<Term>,
    licensed_by: Option<Pos>,
}

// R-TERM-04 SCOPE-CLOSE. A shared check covers each pending leaf.
// It contributes no assumptions. A local close retains its own location.
pub(super) struct Leaf<'p> {
    pub pos: Pos,
    lines: &'p [ProofLine],
    complete: bool,
    start: Option<Box<guards::Start<'p>>>,
}

impl<'p> Leaf<'p> {
    pub(super) fn new(proof: &'p Proof, covered: Option<Pos>) -> Result<Self> {
        let ProofKind::Close { lines, complete } = &proof.kind else {
            return Err(proof.pos.error("expected a close proof"));
        };
        Ok(Self {
            pos: if *complete {
                proof.pos
            } else {
                covered.unwrap_or(proof.pos)
            },
            lines,
            complete: *complete || covered.is_some(),
            start: None,
        })
    }
}

impl Context<'_> {
    pub(super) fn close_outcome(&self, proof: Leaf<'_>, goal: &Term) -> Result<Outcome> {
        self.evaluate_close(proof, goal, |_| {})
    }

    fn evaluate_close(
        &self,
        proof: Leaf<'_>,
        goal: &Term,
        observe: impl FnMut(Evidence<'_>),
    ) -> Result<Outcome> {
        let mut observe = observe;
        let mut replay = if let Some(seed) = proof.start {
            match seed.enter(&mut observe) {
                Ok(replay) => replay,
                Err(open) => return Ok(self.explained(*open)),
            }
        } else {
            Replay::new(self, goal, proof.lines)
        };
        if let Some(open) = replay.run(proof.lines, observe)? {
            return Ok(self.explained(open));
        }
        Ok(match replay.finish(goal, proof.complete) {
            Outcome::Open(open) => self.explained(open),
            checked => checked,
        })
    }

    fn explained(&self, mut open: Open) -> Outcome {
        open.message = self.explain_open(open.message);
        Outcome::Open(open)
    }

    fn prepare_use(
        &mut self,
        item: &Use,
        used: &mut Names,
        budget: &mut usize,
    ) -> std::result::Result<PreparedUse, UseError> {
        explicit_reference(&item.name, item.pos)?;
        let call = if item.name.contains(['[', ']', ',']) {
            Applied::parse(&item.name)
                .ok_or_else(|| item.pos.error("invalid sort arguments on use"))?
        } else {
            Applied {
                head: &item.name,
                args: Vec::new(),
            }
        };
        let mut recursive = false;
        let formula = if let Some(formula) = self.proofs.get(&item.name) {
            formula.clone()
        } else if let Some(fact) = self.theory.facts.get(call.head) {
            used.insert(call.head.into());
            self.theory
                .env
                .specialize(&fact.statement, &fact.sort_params, &call, item.pos)?
        } else if let Some(statement) = self.group.as_ref().and_then(|g| g.statement(call.head)) {
            if call.args != self.theory.env.rigids() {
                return Err(item
                    .pos
                    .error("recursive use must preserve the sort parameters in order")
                    .into());
            }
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
        let decrease = if recursive {
            self.group
                .as_ref()
                .expect("recursive application scope")
                .application(call.head, &arguments, item.pos, false)?
        } else {
            None
        };
        Ok(PreparedUse {
            formula,
            arguments,
            decrease,
        })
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

fn account(term: &Term, remaining: &mut usize) -> std::result::Result<(), UseError> {
    if term.fits(0, remaining) {
        Ok(())
    } else {
        Err(UseError::Limit)
    }
}

struct PreparedUse {
    formula: Term,
    arguments: Vec<Term>,
    decrease: Option<Term>,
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
