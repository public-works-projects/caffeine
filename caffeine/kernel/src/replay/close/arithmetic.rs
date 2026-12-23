//! R-ARITH-01, AR-CLOSE and R-POINT-02. Arithmetic rows derived from
//! ordinary facts remain in scope. Any dependence on the negated target
//! confines the row to the current refutation.
use super::{Context, Instance, Term, UseError};
use crate::core::arithmetic::Checker;
use crate::syntax::{ArithmeticRule as A, ArithmeticStep, Expr, Pos};
use std::collections::BTreeMap;

mod operands;
mod rows;
mod verify;
use rows::Rows;
use verify::verify;

#[cfg(test)]
mod tests;

const MAX_STEPS: usize = 4096;
const MAX_REFERENCES: usize = 32768;

pub(super) fn whole_fact(instance: &Instance) -> Option<Term> {
    // The index counts use lines, not products of witness elimination.
    match instance.facts.as_slice() {
        [one] if !one.has_quantifier() => Some(one.clone()),
        _ => None,
    }
}

#[derive(Clone)]
enum CheckedRow {
    Ordinary(Term),
    Private(Term),
    Suspended(Term),
    Retired,
}

#[derive(Clone)]
pub(super) struct Arithmetic {
    negated_goal: Term,
    derived: BTreeMap<String, CheckedRow>,
    private_labels: Vec<String>,
    suspended: Option<SuspendedGoal>,
    checker: Checker,
    nodes: usize,
    references: usize,
    steps: usize,
}

#[derive(Clone)]
struct SuspendedGoal {
    negated_goal: Term,
    labels: Vec<String>,
}

impl Arithmetic {
    pub(super) fn new(goal: &Term) -> Self {
        Self {
            negated_goal: refutation_assumption(goal),
            derived: BTreeMap::new(),
            private_labels: Vec::new(),
            suspended: None,
            checker: Checker::default(),
            nodes: super::USE_NODES,
            references: MAX_REFERENCES,
            steps: MAX_STEPS,
        }
    }

    pub(super) fn has_label(&self, name: &str) -> bool {
        self.derived.contains_key(name)
    }

    pub(super) fn depends_on_goal(&self, name: &str) -> bool {
        matches!(self.derived.get(name), Some(CheckedRow::Private(_)))
    }

    pub(super) fn reset_goal(&mut self, goal: &Term) {
        self.negated_goal = refutation_assumption(goal);
        // Keep the labels reserved. Only visit rows checked in this refutation.
        for name in self.private_labels.drain(..) {
            let row = self
                .derived
                .get_mut(&name)
                .expect("a private label has a checked row");
            *row = CheckedRow::Retired;
        }
    }

    // TERM-SPLIT. Child statements may use ordinary rows. Rows justified
    // under the main refutation keep their names but stay unavailable.
    pub(super) fn suspend_goal(&mut self) {
        assert!(
            self.suspended.is_none(),
            "arithmetic goal already suspended"
        );
        let labels = std::mem::take(&mut self.private_labels);
        for label in &labels {
            let row = self.derived.get_mut(label).expect("checked private label");
            let CheckedRow::Private(term) = std::mem::replace(row, CheckedRow::Retired) else {
                unreachable!("active private label must own its term");
            };
            *row = CheckedRow::Suspended(term);
        }
        self.suspended = Some(SuspendedGoal {
            negated_goal: self.negated_goal.clone(),
            labels,
        });
    }

    // Restore only after reset_goal has discharged any child-private rows
    // and selected the original goal again.
    pub(super) fn resume_goal(&mut self) {
        assert!(
            self.private_labels.is_empty(),
            "child arithmetic goal is still active"
        );
        let saved = self
            .suspended
            .take_if(|saved| saved.negated_goal == self.negated_goal)
            .expect("restore the suspended arithmetic goal before resuming it");
        for label in &saved.labels {
            let row = self
                .derived
                .get_mut(label)
                .expect("checked suspended label");
            let CheckedRow::Suspended(term) = std::mem::replace(row, CheckedRow::Retired) else {
                unreachable!("suspended label must own its term");
            };
            *row = CheckedRow::Private(term);
        }
        self.private_labels = saved.labels;
    }

    pub(super) fn check(
        &mut self,
        scope: &Context<'_>,
        applications: &[Option<Term>],
        step: &ArithmeticStep,
    ) -> Result<Term, UseError> {
        self.steps = self.steps.checked_sub(1).ok_or(UseError::Limit)?;
        let pos = step.pos;
        self.validate_label(scope, step)?;
        let at_step = |mut error: crate::syntax::Error| {
            error.message = format!("arith {}: {}", step.name, error.message);
            UseError::Malformed(error)
        };
        if let A::Division(e) = &step.rule {
            operands::preflight([&step.conclusion, &e.dividend, &e.divisor], self.nodes, pos)?;
        }
        let value = scope
            .theory
            .formula(&step.conclusion, &scope.locals, pos)
            .map_err(at_step)?;
        super::account(&value, &mut self.nodes)?;
        if value.has_quantifier() {
            return Err(at_step(pos.error("arithmetic conclusions must be ground")));
        }
        let cost = match &step.rule {
            A::Lin(pairs) => pairs.len(),
            A::Split(step) => {
                if step.left.is_empty() || step.right.is_empty() {
                    return Err(at_step(pos.error("a split needs both linear combinations")));
                }
                if step.left.len() > 100
                    || step.right.len() > 100
                    || step.variable.len() > crate::core::EXPRESSION_NODES
                {
                    return Err(UseError::Limit);
                }
                step.left.len() + step.right.len()
            }
            _ => 2,
        };
        self.references = self.references.checked_sub(cost).ok_or(UseError::Limit)?;
        let rows = Rows {
            premises: &scope.proofs,
            applications,
            negated_goal: &self.negated_goal,
            derived: &self.derived,
        };
        let depends_on_goal = verify(
            scope,
            &rows,
            &mut self.checker,
            step,
            &value,
            &mut self.nodes,
        )
        .map_err(|failure| match failure {
            UseError::Malformed(error) => at_step(error),
            UseError::Limit => UseError::Limit,
        })?;
        let row = if depends_on_goal {
            self.private_labels.push(step.name.clone());
            CheckedRow::Private(value.clone())
        } else {
            CheckedRow::Ordinary(value.clone())
        };
        self.derived.insert(step.name.clone(), row);
        Ok(value)
    }

    fn validate_label(&self, scope: &Context<'_>, step: &ArithmeticStep) -> Result<(), UseError> {
        scope.fresh(&step.name, step.pos)?;
        if step.name.is_empty() || step.name.starts_with('@') || self.has_label(&step.name) {
            return Err(step
                .pos
                .error(format!(
                    "invalid or repeated arithmetic label '{}'",
                    step.name
                ))
                .into());
        }
        Ok(())
    }
}

fn refutation_assumption(goal: &Term) -> Term {
    goal.as_negation()
        .cloned()
        .unwrap_or_else(|| Term::negate(goal.clone()))
}
