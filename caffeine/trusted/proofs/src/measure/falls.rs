//! Which whole numbers of a measure get smaller. `caffeine_numbers::fall`
//! decides it. Here its answers become entries of the table for `decreases`.
use super::Relation::{self, Same, Smaller, Unknown};
use caffeine_language::syntax::{Formula, Term};
use caffeine_numbers::fall::{Fall, Known};
use caffeine_numbers::{Exhausted, Work};

/// The comparisons of the whole numbers of two measures, below and to the
/// right of the table of the inputs.
pub struct Falls<'a> {
    /// By new number, then by old number: the facts that it rests on, or why
    /// nothing is known.
    pub cells: Vec<Vec<std::result::Result<Vec<Formula<'a>>, String>>>,
}

impl<'a> Falls<'a> {
    /// `new` are the numbers of the use, with its values put in.
    pub fn add(
        (table, columns): (&mut Vec<Vec<Relation>>, usize),
        (new, old): (&[Term<'a>], &[Term<'a>]),
        facts: &[Formula<'a>],
        whole: &dyn Fn(&Term<'a>) -> bool,
        work: &mut usize,
    ) -> std::result::Result<Self, Exhausted> {
        table
            .iter_mut()
            .for_each(|row| row.resize(columns + old.len(), Unknown));
        if new.is_empty() || old.is_empty() {
            table.extend(new.iter().map(|_| vec![Unknown; columns + old.len()]));
            return Ok(Self { cells: vec![] });
        }
        let mut left = Work(*work);
        let mut known = Known::new(facts, whole, &mut left)?;
        let mut cells = vec![];
        for new in new {
            let (mut line, mut row) = (vec![], vec![Unknown; columns]);
            for old in old {
                let fact = |at: Option<usize>| at.map(|at| facts[at].clone());
                let (relation, cell) = match known.fall(old, new, &mut left)? {
                    Fall::Same(why) => (Same, Ok(fact(why).into_iter().collect())),
                    Fall::Smaller { floor, less } => {
                        let why = fact(Some(floor)).into_iter().chain(fact(less));
                        (Smaller, Ok(why.collect()))
                    }
                    Fall::NoFloor => (
                        Unknown,
                        Err(format!(
                            "a lower bound of `{old}` that is known here, like `{old} >= 0`"
                        )),
                    ),
                    Fall::NotLess => (
                        Unknown,
                        Err(format!("`{new} < {old}`, and that is not known here")),
                    ),
                };
                row.push(relation);
                line.push(cell);
            }
            table.push(row);
            cells.push(line);
        }
        *work = left.0;
        Ok(Self { cells })
    }
}
