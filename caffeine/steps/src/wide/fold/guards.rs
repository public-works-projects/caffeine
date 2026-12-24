use super::*;

pub(super) enum Guard<'f, 'a> {
    Other(&'f Formula<'a>, bool),
    Siblings(&'f [Formula<'a>], usize, bool),
}

impl<'a> Guard<'_, 'a> {
    pub(super) fn clauses(self, compiler: &mut Compiler<'a>, budget: &mut Budget) -> Option<Cnf> {
        match self {
            Self::Other(formula, sign) => compiler.compile(formula, sign, budget),
            Self::Siblings(parts, excluded, sign) => {
                budget.charge(parts.len())?;
                let siblings = parts
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| *i != excluded)
                    .map(|(_, part)| compiler.compile(part, sign, budget))
                    .collect::<Option<Vec<_>>>()?;
                cnf::disjunction(&siblings, budget)
            }
        }
    }
}

// An authored signed disjunction supplies explicit guards, even when its
// siblings mention a variable of the candidate. The clauses are still verified
// against the original database. We do not combine guards from other levels.
pub(super) fn children<'f, 'a>(
    formula: &'f Formula<'a>,
    positive: bool,
    mut visit: impl FnMut(&'f Formula<'a>, bool, Option<Guard<'f, 'a>>) -> Option<()>,
) -> Option<()> {
    match formula {
        Formula::And(parts) | Formula::Or(parts) => {
            let disjunctive = matches!(formula, Formula::Or(_)) == positive;
            for (index, part) in parts.iter().enumerate() {
                let guard = disjunctive.then_some(Guard::Siblings(parts, index, positive));
                visit(part, positive, guard)?;
            }
            Some(())
        }
        Formula::Implies(left, right) => {
            let left_guard = positive.then_some(Guard::Other(right, true));
            let right_guard = positive.then_some(Guard::Other(left, false));
            visit(left, !positive, left_guard)?;
            visit(right, positive, right_guard)
        }
        Formula::Iff(left, right) => {
            visit(left, true, None)?;
            visit(right, true, None)
        }
        Formula::Not(_) | Formula::Atomic(_) | Formula::False => Some(()),
    }
}
