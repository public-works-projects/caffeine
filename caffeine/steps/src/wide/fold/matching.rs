use super::*;

use std::sync::Arc;

#[derive(Clone, Default)]
pub(in crate::wide) struct Postings(BTreeMap<Lit, Vec<Arc<Clause>>>);

impl Postings {
    pub(in crate::wide) fn insert(&mut self, clause: &Clause, budget: &mut Budget) -> Option<()> {
        budget.charge(1 + clause.len())?;
        let clause = Arc::new(clause.clone());
        for &lit in clause.iter() {
            budget.charge(search_cost(self.0.len()))?;
            let cells = self.0.entry(lit).or_default();
            budget.charge((1 + clause.len()).checked_mul(search_cost(cells.len()))?)?;
            let index = cells.binary_search(&clause).err()?;
            budget.charge(cells.len() - index)?;
            cells.insert(index, Arc::clone(&clause));
        }
        Some(())
    }

    fn cells(&self, lit: Lit) -> &[Arc<Clause>] {
        self.0.get(&lit).map_or(&[], Vec::as_slice)
    }
}

pub(super) struct Index<'a> {
    base: &'a BTreeMap<Clause, usize>,
    postings: &'a Postings,
}

pub(super) struct Group {
    pub(super) guard: Clause,
    pub(super) witnesses: Vec<usize>,
}

impl<'a> Index<'a> {
    pub(super) fn new(base: &'a BTreeMap<Clause, usize>, postings: &'a Postings) -> Self {
        Self { base, postings }
    }

    pub(super) fn groups(
        &self,
        side: &Cnf,
        variables: &BTreeSet<Lit>,
        offered: BTreeSet<Clause>,
        budget: &mut Budget,
    ) -> Option<Vec<Group>> {
        // A qualifying side has a nonempty cell: an empty cell would make
        // the opposite CNF tautological. Every complete match includes this
        // anchor and must therefore occur in its rarest literal's postings.
        let anchor = side.first()?;
        budget.charge(anchor.len())?;
        let &literal = anchor
            .iter()
            .min_by_key(|&&literal| self.postings.cells(literal).len())?;
        let mut groups = Vec::new();
        for cell in self.postings.cells(literal) {
            if let Some(guard) = residual(cell, anchor, variables, budget)?
                && let Some(witnesses) = self.witnesses(side, &guard, budget)?
            {
                groups.push(Group { guard, witnesses });
            }
        }
        for guard in offered {
            if let Some(witnesses) = self.witnesses(side, &guard, budget)? {
                groups.push(Group { guard, witnesses });
            }
        }
        Some(groups)
    }

    fn witnesses(
        &self,
        side: &Cnf,
        guard: &[Lit],
        budget: &mut Budget,
    ) -> Option<Option<Vec<usize>>> {
        budget.charge(side.len())?;
        let mut witnesses = Vec::with_capacity(side.len());
        for cell in side {
            let width = guard.len().checked_add(cell.len())?;
            budget.charge(
                width
                    .checked_add(1)?
                    .checked_mul(search_cost(self.base.len()))?,
            )?;
            let mut matched = merge(guard, cell, width);
            matched.dedup();
            if matched.windows(2).any(|pair| pair[0] ^ 1 == pair[1]) {
                continue;
            }
            let Some(&index) = self.base.get(&matched) else {
                return Some(None);
            };
            witnesses.push(index);
        }
        // All guard-or-cell rows are checked original premises. Reverse
        // distribution gives guard or the conjunction of the required cells.
        Some((!witnesses.is_empty()).then_some(witnesses))
    }
}

fn residual(
    cell: &[Lit],
    mut anchor: &[Lit],
    variables: &BTreeSet<Lit>,
    budget: &mut Budget,
) -> Option<Option<Clause>> {
    budget.charge(1)?;
    let Some(width) = cell.len().checked_sub(anchor.len()) else {
        return Some(None);
    };
    budget.charge(cell.len().checked_mul(search_cost(variables.len()))?)?;
    let mut guard = Vec::with_capacity(width);
    for &literal in cell {
        if anchor.first() == Some(&literal) {
            anchor = &anchor[1..];
        } else if anchor.first().is_some_and(|&next| next < literal)
            || variables.contains(&(literal & !1))
        {
            return Some(None);
        } else {
            guard.push(literal);
        }
    }
    Some(anchor.is_empty().then_some(guard))
}

fn merge(mut left: &[Lit], mut right: &[Lit], width: usize) -> Clause {
    let mut combined = Vec::with_capacity(width);
    while let (Some((&a, rest_a)), Some((&b, rest_b))) = (left.split_first(), right.split_first()) {
        if a < b {
            combined.push(a);
            left = rest_a;
        } else {
            combined.push(b);
            right = rest_b;
        }
    }
    combined.extend_from_slice(left);
    combined.extend_from_slice(right);
    combined
}
