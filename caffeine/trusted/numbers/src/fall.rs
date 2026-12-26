//! Whether a whole number gets smaller, for a use of a proof or a definition
//! by itself. A number may fall as long as it is not below a floor: from a
//! number `old >= c`, for a written number c, to one below `old`. The floors
//! of all uses in a file are finitely many, so one of them is the lowest, and
//! no number can fall for ever.
use crate::int::Int;
use crate::poly::{Atoms, Poly};
use crate::truth::{Row, Whole, questions};
use crate::{Exhausted, Work};
use caffeine_language::syntax::{Formula, Term};

/// What was found. A number is the place of the fact that says so. Nothing
/// is there where calculating is enough.
pub enum Fall {
    Same(Option<usize>),
    Smaller {
        floor: usize,
        less: Option<usize>,
    },
    /// It is not known that the old number is at least some written number.
    NoFloor,
    /// It is not known that the new number is below the old one.
    NotLess,
}

/// The facts, each as what it says is `>= 0` or `= 0`.
pub struct Known<'a> {
    rows: Vec<Vec<Row>>,
    atoms: Atoms<'a>,
}

impl<'a> Known<'a> {
    pub fn new(
        facts: &[Formula<'a>],
        whole: Whole<'_, 'a>,
        work: &mut Work,
    ) -> Result<Self, Exhausted> {
        let (mut rows, mut atoms) = (vec![], Atoms::default());
        for fact in facts {
            let fact = std::slice::from_ref(fact);
            // `false` adds no row of its own.
            let found = questions(fact, &Formula::False, whole, &mut atoms, work);
            if work.0 == 0 {
                return Err(Exhausted);
            }
            // Anything else than a comparison says nothing here.
            let found = found.ok().and_then(|mut all| all.pop());
            rows.push(found.map(|found| found.rows).unwrap_or_default());
        }
        Ok(Self { rows, atoms })
    }

    pub fn fall(
        &mut self,
        old: &Term<'a>,
        new: &Term<'a>,
        work: &mut Work,
    ) -> Result<Fall, Exhausted> {
        let (old, new) = (self.atoms.poly(old, work)?, self.atoms.poly(new, work)?);
        let gap = old.minus(&new, work)?;
        let fixed = gap.as_number();
        if fixed.as_ref().is_some_and(Int::is_zero) {
            return Ok(Fall::Same(None));
        }
        if fixed.is_none()
            && let Some(same) = self.equal(&gap, work)?
        {
            return Ok(Fall::Same(Some(same)));
        }
        // The one place that decides what needs no line of its own: `n - 1 < n`
        // is only calculated. With `None` here it would need a line.
        let less = match fixed {
            Some(n) if n.is_positive() => None,
            Some(_) => return Ok(Fall::NotLess),
            None => match self.at_least(&gap, Int::is_positive, work)? {
                Some(line) => Some(line),
                None => return Ok(Fall::NotLess),
            },
        };
        Ok(match self.at_least(&old, |_| true, work)? {
            Some(floor) => Fall::Smaller { floor, less },
            None => Fall::NoFloor,
        })
    }

    // The fact that says `p = 0`.
    fn equal(&self, p: &Poly, work: &mut Work) -> Result<Option<usize>, Exhausted> {
        let minus = p.negated();
        for (at, rows) in self.rows.iter().enumerate() {
            work.spend(1 + rows.len())?;
            if rows
                .iter()
                .any(|row| matches!(row, Row::Zero(q) if q == p || *q == minus))
            {
                return Ok(Some(at));
            }
        }
        Ok(None)
    }

    // The first fact that says `p >= n`, for a number n that will do.
    fn at_least(
        &self,
        p: &Poly,
        enough: impl Fn(&Int) -> bool,
        work: &mut Work,
    ) -> Result<Option<usize>, Exhausted> {
        for (at, rows) in self.rows.iter().enumerate() {
            for row in rows {
                let says = match row {
                    Row::AtLeastZero(q) => vec![q.clone()],
                    Row::Zero(q) => vec![q.clone(), q.negated()],
                    Row::NotZero(_) => vec![],
                };
                for q in says {
                    // q >= 0 is p >= p - q.
                    let least = p.minus(&q, work)?.as_number();
                    if least.is_some_and(|n| enough(&n)) {
                        return Ok(Some(at));
                    }
                }
            }
        }
        Ok(None)
    }
}
