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
                    Clause::Unit(lit) => {
                        assign_unit(assignment, lit);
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
    let mut index = 0;
    while index < clause.len() {
        let lit = clause[index];
        let Lit(id, sign) = lit;
        let value = assignment[id];
        match value {
            Some(value) => {
                if value == sign {
                    return Clause::NoAction;
                }
            }
            None => match unit {
                Some(_) => return Clause::NoAction,
                None => unit = Some(lit),
            },
        }
        index += 1;
    }
    match unit {
        None => Clause::Conflict,
        Some(lit) => Clause::Unit(lit),
    }
}

fn assign_unit(assignment: &mut [Option<bool>], Lit(id, sign): Lit) {
    assignment[id] = Some(sign);
}

#[cfg(test)]
mod tests;
