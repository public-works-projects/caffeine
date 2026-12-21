use super::{BOOL, Budget, Checked, Lit, Problem};

type Assignment = Vec<Option<bool>>;

impl Problem<'_> {
    pub(super) fn search(&self, budget: &mut Budget) -> Checked<Option<Assignment>> {
        self.split(vec![None; self.terms.len()], budget)
    }

    // [DavisEtAl1962] M. Davis, G. Logemann and D. Loveland, A Machine
    // Program for Theorem-Proving (1962), Rules I and III*. Propagate units
    // and split on both truth values, with a bounded theory check on each branch.
    fn split(
        &self,
        mut assignment: Assignment,
        budget: &mut Budget,
    ) -> Checked<Option<Assignment>> {
        budget.spend(assignment.len())?;
        if !self.propagate(&mut assignment, budget)? || self.conflict(&assignment, budget)? {
            return Ok(None);
        }
        let next = self
            .terms
            .iter()
            .zip(&assignment)
            .position(|((sort, _, _), value)| *sort == BOOL && value.is_none());
        let Some(next) = next else {
            return Ok(Some(assignment));
        };
        assignment[next] = Some(false);
        if let Some(open) = self.split(assignment.clone(), budget)? {
            return Ok(Some(open));
        }
        assignment[next] = Some(true);
        self.split(assignment, budget)
    }

    fn propagate(&self, assignment: &mut [Option<bool>], budget: &mut Budget) -> Checked<bool> {
        loop {
            let mut changed = false;
            for clause in &self.clauses {
                budget.spend(1 + clause.len())?;
                match inspect(clause, assignment) {
                    Clause::Conflict => return Ok(false),
                    Clause::Unit(Lit(id, value)) => {
                        assignment[id] = Some(value);
                        changed = true;
                    }
                    Clause::NoAction => (),
                }
            }
            if !changed {
                return Ok(true);
            }
        }
    }
}

enum Clause {
    Conflict,
    Unit(Lit),
    NoAction,
}

fn inspect(clause: &[Lit], assignment: &[Option<bool>]) -> Clause {
    let mut unit = None;
    for &lit @ Lit(id, sign) in clause {
        match assignment[id] {
            Some(value) if value == sign => return Clause::NoAction,
            Some(_) => (),
            None if unit.is_none() => unit = Some(lit),
            None => return Clause::NoAction,
        }
    }
    unit.map_or(Clause::Conflict, Clause::Unit)
}
