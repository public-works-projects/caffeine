//! Distinct positions in declaration order. Every accepted cancellation
//! needs weak Max support, but only the kernel comparator decides whether
//! a retained occurrence was also needed for a strict replacement.
use super::{Budget, Kind, Problem, Relation, compare};

struct Choice {
    possible: Vec<u64>,
    required: Vec<u64>,
}

impl Choice {
    fn consistent(&self) -> bool {
        self.possible
            .iter()
            .zip(&self.required)
            .all(|(p, r)| p & r == *r)
    }

    fn undecided(&self, member: usize, candidates: u64) -> Option<(usize, u64)> {
        let possible = self.possible[member];
        let free = possible & !self.required[member] & candidates;
        if free == 0 || possible.is_power_of_two() {
            return None;
        }
        Some((member, 1 << free.trailing_zeros()))
    }

    fn split(mut self, member: usize, bit: u64, pending: &mut Vec<Self>) {
        let mut smaller = self.possible.clone();
        smaller[member] &= !bit;
        let required = self.required.clone();
        self.required[member] |= bit;
        pending.push(self);
        pending.push(Self {
            possible: smaller,
            required,
        });
    }
}

enum Outcome {
    Productive,
    Branch(usize, u64),
    Impossible,
}

impl Problem<'_> {
    pub(super) fn multiset(&self, residual: &[usize], budget: &mut Budget) -> Option<Vec<u64>> {
        // Use an explicit stack. There can be 32 × 64 membership decisions.
        let mut pending = vec![Choice {
            possible: self.full(),
            required: vec![0; self.positions.len()],
        }];
        while let Some(mut choice) = pending.pop() {
            budget.spend(choice.possible.len())?;
            if !self.propagate(residual, Kind::Multiset, None, &mut choice.possible, budget)?
                || !choice.consistent()
            {
                continue;
            }
            match self.classify(residual, &choice, budget)? {
                Outcome::Productive => return Some(choice.possible),
                Outcome::Branch(member, bit) => choice.split(member, bit, &mut pending),
                Outcome::Impossible => (),
            }
        }
        None
    }

    fn classify(
        &self,
        residual: &[usize],
        choice: &Choice,
        budget: &mut Budget,
    ) -> Option<Outcome> {
        let masks = &choice.possible;
        let levels = self.levels(Kind::Multiset, masks);
        let mut strict = false;
        let mut change = None;
        for &index in residual {
            let (a, b, rows) = &self.calls[index];
            let before = &levels[*a];
            let after = &levels[*b];
            budget.spend(1 + rows.len() + before.indices().len() * after.indices().len())?;
            let either = || {
                choice
                    .undecided(*b, u64::MAX)
                    .or_else(|| choice.undecided(*a, u64::MAX))
            };
            match compare(before, after, rows) {
                Relation::Smaller => strict = true,
                Relation::Same => change = change.or_else(either),
                // This comparison cannot change unless an endpoint changes.
                Relation::Unknown => {
                    let shared = self.tables[index].competing(masks);
                    return Some(branch(choice.undecided(*b, shared).or_else(either)));
                }
            }
        }
        Some(if strict {
            Outcome::Productive
        } else {
            branch(change)
        })
    }
}

fn branch(choice: Option<(usize, u64)>) -> Outcome {
    match choice {
        Some((member, bit)) => Outcome::Branch(member, bit),
        None => Outcome::Impossible,
    }
}
