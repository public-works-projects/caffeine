//! How often each row is taken. Nothing here is believed, see `plan`.
use crate::int::Int;
use crate::poly::{Poly, Product, size};
use crate::truth::{Row, Way};
use crate::{Exhausted, Work};
use std::cmp::Ordering;
use std::collections::BTreeMap;

// Whole numbers. What is meant is each divided by `under`, which is positive.
struct Table {
    lines: Vec<Vec<Int>>,
    under: Int,
}

/// How often each row is taken so that the sum cannot be, if there is a way.
/// By the lemma of Farkas, [DvorakKolmogorov2026] Thms 1.1 and 1.2, there is
/// one exactly if the rows have no common solution among the fractions. Here
/// each product counts as an unknown of its own, and `not p = 0` is left out.
/// The simplex method with Bland's rule finds it and always ends, [Goemans2015]
/// §2.4.2, Thm 2.2. All fractions have the same denominator, which
/// is left out in the end: any multiple of the answer is an answer.
pub fn sum(rows: &[Row], work: &mut Work) -> Result<Option<Way>, Exhausted> {
    let mut names: BTreeMap<&Product, usize> = BTreeMap::new();
    // Each column is a row of the question. One `= 0` may be taken with both signs.
    let mut columns = vec![];
    for (at, row) in rows.iter().enumerate() {
        let (p, signs): (_, &[bool]) = match row {
            Row::AtLeastZero(p) => (p, &[false]),
            Row::Zero(p) if *p != Poly::default() => (p, &[false, true]),
            _ => continue,
        };
        columns.extend(signs.iter().map(|&minus| (at, p, minus)));
        for (product, _) in p.parts().filter(|part| !part.0.is_empty()) {
            let next = names.len();
            names.entry(product).or_insert(next);
        }
    }
    let (last, wide) = (names.len(), columns.len());
    // Every product must cancel, and the constant must be -1.
    let mut lines = vec![vec![Int::default(); wide + 1]; last + 2];
    for (column, (_, p, minus)) in columns.iter().enumerate() {
        for (product, n) in p.parts() {
            let line = names.get(product);
            let turned = *minus != line.is_none();
            let n = if turned { n.negated() } else { n.clone() };
            lines[*line.unwrap_or(&last)][column] = n;
        }
    }
    lines[last][wide] = Int::from(1);
    for column in 0..=wide {
        let all = lines[..=last].iter();
        lines[last + 1][column] = all.fold(Int::default(), |sum, line| sum.plus(&line[column]));
    }
    let mut table = Table {
        lines,
        under: Int::from(1),
    };
    // Which column each line stands for. At first none.
    let mut basis = vec![usize::MAX; last + 1];
    work.spend((last + 2) * (wide + 1))?;
    while !table.lines[last + 1][wide].is_zero() {
        work.spend((last + 2) * (wide + 1))?;
        let Some(enter) = (0..wide).find(|&at| table.lines[last + 1][at].is_positive()) else {
            return Ok(None);
        };
        let Some(leave) = table.leave(enter, &basis, work)? else {
            return Ok(None);
        };
        table.pivot(leave, enter, work)?;
        basis[leave] = enter;
    }
    let mut taken = vec![Int::default(); rows.len()];
    for (line, &column) in table.lines.iter().zip(&basis) {
        if let Some((at, _, minus)) = columns.get(column) {
            taken[*at] = match minus {
                false => taken[*at].plus(&line[wide]),
                true => taken[*at].minus(&line[wide]),
            };
        }
    }
    let taken = taken.into_iter().enumerate();
    Ok(Some(Way::Sum(
        taken.filter(|(_, n)| !n.is_zero()).collect(),
    )))
}

impl Table {
    // The line with the least last number divided by the one in the column.
    fn leave(
        &self,
        enter: usize,
        basis: &[usize],
        work: &mut Work,
    ) -> Result<Option<usize>, Exhausted> {
        let mut best: Option<usize> = None;
        for (at, line) in self.lines[..basis.len()].iter().enumerate() {
            if !line[enter].is_positive() {
                continue;
            }
            let Some(old) = best else {
                best = Some(at);
                continue;
            };
            let end = line.len() - 1;
            let other = &self.lines[old];
            work.spend(cost(&line[end], &other[enter]) + cost(&other[end], &line[enter]))?;
            let one = line[end].times(&other[enter]);
            let two = other[end].times(&line[enter]);
            let order = match (one.less(&two), one == two) {
                (true, _) => Ordering::Less,
                (_, true) => basis[at].cmp(&basis[old]),
                _ => Ordering::Greater,
            };
            if order.is_lt() {
                best = Some(at);
            }
        }
        Ok(best)
    }

    // Multiply crosswise, then divide by the number that the step before turned
    // on. That leaves no rest: [MiddekeJeffreyKoutschan2020] §2 proves it for
    // the lines below the one that is turned on, Bareiss's method. [Avis2000]
    // §7 states it for all other lines, as here, for the simplex method. If it
    // left one, the answer would be wrong and `truth` would refuse it.
    fn pivot(&mut self, leave: usize, enter: usize, work: &mut Work) -> Result<(), Exhausted> {
        let row = self.lines[leave].clone();
        let by = &row[enter];
        for (at, line) in self.lines.iter_mut().enumerate() {
            if at == leave {
                continue;
            }
            let times = line[enter].clone();
            for (n, m) in line.iter_mut().zip(&row) {
                if n.is_zero() && (m.is_zero() || times.is_zero()) {
                    continue;
                }
                work.spend(cost(n, by) + cost(&times, m))?;
                let new = n.times(by).minus(&times.times(m));
                work.spend(cost(&new, &self.under))?;
                *n = match self.under.is_unit() {
                    true => new,
                    false => new.divided(&self.under).ok_or(Exhausted)?.0,
                };
            }
        }
        self.under = by.clone();
        Ok(())
    }
}

// What multiplying or dividing two numbers costs.
fn cost(a: &Int, b: &Int) -> usize {
    1 + size(a) * size(b) / 8
}
