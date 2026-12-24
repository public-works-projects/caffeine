use super::*;
use std::cmp::Ordering;

pub(super) fn falsity(budget: &mut Budget) -> Option<Cnf> {
    budget.generated(0)?;
    Some(vec![vec![]])
}

fn is_false(cnf: &[Clause]) -> bool {
    matches!(cnf, [clause] if clause.is_empty())
}

pub(super) fn conjunction(
    parts: impl IntoIterator<Item = Cnf>,
    budget: &mut Budget,
) -> Option<Cnf> {
    let mut all = Vec::new();
    for part in parts {
        budget.charge(part.len().checked_add(1)?)?;
        if is_false(&part) {
            return Some(part);
        }
        all.extend(part);
    }
    order_clauses(all, budget)
}

pub(in crate::wide) fn disjunction<'p>(
    parts: impl IntoIterator<Item = &'p Cnf>,
    budget: &mut Budget,
) -> Option<Cnf> {
    let mut factors = Vec::new();
    for part in parts {
        budget.charge(1)?;
        if part.is_empty() {
            return Some(vec![]);
        }
        if !is_false(part) {
            factors.push(part);
        }
    }
    if factors.is_empty() {
        return falsity(budget);
    }
    raw_product(&factors, budget)
}

fn raw_product(factors: &[&Cnf], budget: &mut Budget) -> Option<Cnf> {
    budget.charge(factors.len())?;
    // Avoid allocating even the first member of a product which
    // cannot fit. Factors here are nonempty. Division cannot overflow.
    let mut room = budget.clauses;
    for factor in factors {
        room /= factor.len();
        if room == 0 {
            budget.product_too_large = true;
            return None;
        }
    }
    let mut indices = vec![0; factors.len()];
    let mut clauses = Vec::new();
    loop {
        budget.charge(factors.len().checked_mul(2)?)?;
        let selected = factors.iter().zip(&indices).map(|(part, &i)| &part[i]);
        if let Some(clause) = product_clause(selected, budget)? {
            clauses.push(clause);
        }
        if !advance(factors, &mut indices) {
            break;
        }
    }
    order_clauses(clauses, budget)
}

// One mixed-radix position per factor. The product size needs no integer
// representation and no allocation until its next clause has been charged.
fn advance(factors: &[&Cnf], indices: &mut [usize]) -> bool {
    for (part, i) in factors.iter().zip(indices).rev() {
        *i += 1;
        if *i < part.len() {
            return true;
        }
        *i = 0;
    }
    false
}

fn product_clause<'p>(
    selected: impl Iterator<Item = &'p Clause> + Clone,
    budget: &mut Budget,
) -> Option<Option<Clause>> {
    let width = selected
        .clone()
        .try_fold(0usize, |total, clause| total.checked_add(clause.len()))?;
    // Include duplicate literals and clauses that will be discarded.
    budget.generated(width)?;
    let mut lits = Vec::with_capacity(width);
    for clause in selected {
        lits.extend_from_slice(clause);
    }
    let lits = ordered(lits, budget, |a, b, work| {
        work.charge(1)?;
        Some(a.cmp(b))
    })?;
    budget.charge(lits.len())?;
    let tautology = lits.windows(2).any(|pair| pair[0] ^ 1 == pair[1]);
    Some((!tautology).then_some(lits))
}

fn order_clauses(clauses: Cnf, budget: &mut Budget) -> Option<Cnf> {
    ordered(clauses, budget, |a, b, work| {
        work.charge(a.len().min(b.len()).checked_add(1)?)?;
        Some(a.cmp(b))
    })
}

// Fallible comparison keeps the budget authoritative even when many
// clauses share a long prefix. No partially ordered output escapes.
fn ordered<T>(
    mut values: Vec<T>,
    budget: &mut Budget,
    compare: impl Fn(&T, &T, &mut Budget) -> Option<Ordering> + Copy,
) -> Option<Vec<T>> {
    if values.len() < 2 {
        return Some(values);
    }
    budget.charge(values.len().checked_mul(2)?)?;
    let right = values.split_off(values.len() / 2);
    let mut left = ordered(values, budget, compare)?.into_iter().peekable();
    let mut right = ordered(right, budget, compare)?.into_iter().peekable();
    let mut merged = Vec::with_capacity(left.len().checked_add(right.len())?);
    while let (Some(a), Some(b)) = (left.peek(), right.peek()) {
        match compare(a, b, budget)? {
            Ordering::Less => merged.extend(left.next()),
            Ordering::Greater => merged.extend(right.next()),
            Ordering::Equal => {
                merged.extend(left.next());
                let _ = right.next();
            }
        }
    }
    merged.extend(left);
    merged.extend(right);
    Some(merged)
}
