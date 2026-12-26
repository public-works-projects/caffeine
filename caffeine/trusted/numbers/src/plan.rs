//! Works out a `Way` for `truth`. Nothing here is believed. It tries no
//! rules and looks for no facts: the author names the facts and the
//! operation, so what to multiply is settled. What is left is how often each
//! row is taken, and that is a calculation, `sum`.
use crate::int::Int;
use crate::poly::{Atoms, Poly, Product};
use crate::sum::sum;
use crate::truth::{Question, Row, Way};
use crate::{Exhausted, Work};
use caffeine_language::syntax::{Atom, Formula, Term};
use std::collections::BTreeMap;

/// What the author says is done.
#[derive(Clone)]
pub enum How<'a> {
    /// The facts add up to the claim. Without facts this is `by numbers`.
    Add,
    /// The first fact times a term, or the first two times each other.
    Multiply(Option<Term<'a>>),
    /// Both sides of the first fact are this many times those of the claim.
    Divide(Term<'a>),
    /// A term times itself.
    Square(Term<'a>),
}

/// Why no way was found, for the message.
#[derive(Default)]
pub struct Trouble {
    /// Nobody said whether this is above or below zero.
    pub unsigned: Option<Poly>,
    /// The equation cannot be divided by this number, so it cannot hold. Then
    /// every claim follows, but not in the way that the author means.
    pub uneven: Option<Int>,
}

type Found = Result<Option<Way>, Exhausted>;

// What is added to the rows before they are summed, first things first.
pub(crate) enum Step {
    First(Poly, Way),
    Times(usize, usize),
    Scale(usize, Poly),
    // The first row less the second, which is `= 0`.
    Less(usize, usize),
}

// More rows than this have no single reason that a reader could follow.
const ROWS: usize = 64;
// The same with the rows that others have taken the place of.
const ALL: usize = 1024;

pub struct Planner<'p, 'a> {
    pub how: &'p How<'a>,
    pub facts: &'p [Formula<'a>],
    pub claim: &'p Formula<'a>,
    pub atoms: Atoms<'a>,
    pub trouble: Trouble,
}

impl<'a> Planner<'_, 'a> {
    pub fn find(&mut self, question: &Question, atoms: &mut Atoms<'a>, work: &mut Work) -> Found {
        let mut rows = question.rows.clone();
        std::mem::swap(&mut self.atoms, atoms);
        let way = self.close(&mut rows, question.facts, work);
        std::mem::swap(&mut self.atoms, atoms);
        way
    }

    // Suppose each side of an unequal row in turn, the claim first. Then do
    // what the author says, and add up.
    fn close(&mut self, rows: &mut Vec<Row>, facts: usize, work: &mut Work) -> Found {
        if rows.len() > ALL {
            return Err(Exhausted);
        }
        if matches!(self.how, How::Add)
            && let Some((at, bound)) = edge(rows, work)?
        {
            return self.tighten(rows, facts, (at, bound), work);
        }
        let used = |row: &&Row| !matches!(row, Row::Zero(p) if *p == Poly::default());
        if rows.iter().filter(used).count() > ROWS {
            return Err(Exhausted);
        }
        let unequal = |rows: &[Row], from: usize| {
            let mut rows = rows.iter().enumerate().skip(from);
            rows.find_map(|(at, row)| matches!(row, Row::NotZero(_)).then_some(at))
        };
        if let Some(at) = unequal(rows, facts) {
            return self.split(rows, facts, at, work);
        }
        if let Some(way) = self.operate(rows, facts, work)? {
            return Ok(Some(way));
        }
        match unequal(rows, 0) {
            Some(at) => self.split(rows, facts, at, work),
            None => Ok(None),
        }
    }

    // From `p >= 0` and `not p = 0`: `p >= 1`, which takes the place of both.
    fn tighten(
        &mut self,
        rows: &mut [Row],
        facts: usize,
        (at, bound): (usize, usize),
        work: &mut Work,
    ) -> Found {
        let (Row::NotZero(p), Row::AtLeastZero(q)) = (&rows[at], &rows[bound]) else {
            return Ok(None);
        };
        let (above, next) = (p == q, Row::AtLeastZero(q.minus(&Poly::number(1), work)?));
        let mut rows = rows.to_vec();
        rows[at] = Row::Zero(Poly::default());
        rows[bound] = Row::Zero(Poly::default());
        rows.push(next);
        let clash = Way::Sum(vec![(bound, Int::from(1)), (rows.len() - 1, Int::from(1))]);
        let Some(way) = self.close(&mut rows, facts, work)? else {
            return Ok(None);
        };
        // First the side where p is below zero.
        let sides = match above {
            true => [clash, way],
            false => [way, clash],
        };
        Ok(Some(Way::Split(at, Box::new(sides))))
    }

    // The row stays in its place, as what is supposed of it.
    fn split(&mut self, rows: &[Row], facts: usize, at: usize, work: &mut Work) -> Found {
        let Row::NotZero(p) = &rows[at] else {
            return Ok(None);
        };
        let mut sides = vec![];
        for p in [p.negated(), p.clone()] {
            let mut rows = rows.to_vec();
            // Not unequal any more, so that it is not split again.
            rows[at] = Row::Zero(Poly::default());
            rows.push(Row::AtLeastZero(p.minus(&Poly::number(1), work)?));
            let Some(way) = self.close(&mut rows, facts, work)? else {
                return Ok(None);
            };
            sides.push(way);
        }
        let [low, high] = <[Way; 2]>::try_from(sides).expect("two sides");
        Ok(Some(Way::Split(at, Box::new([low, high]))))
    }

    fn operate(&mut self, rows: &mut Vec<Row>, facts: usize, work: &mut Work) -> Found {
        let count = rows.len();
        let mut steps = vec![];
        self.steps(rows, facts, &mut steps, work)?;
        if self.trouble.uneven.is_some() {
            rows.truncate(count);
            return Ok(None);
        }
        let mut way = sum(rows, work)?;
        if way.is_none() && matches!(self.how, How::Add) {
            self.equals(rows, facts, &mut steps, work)?;
            self.inside(rows, &mut steps, work)?;
            way = sum(rows, work)?;
        }
        rows.truncate(count);
        Ok(way.map(|way| {
            steps.into_iter().rev().fold(way, |then, step| {
                let then = Box::new(then);
                match step {
                    Step::First(p, why) => Way::First(p, Box::new([why, *then])),
                    Step::Times(one, other) => Way::Times(one, other, then),
                    Step::Scale(at, by) => Way::Scale(at, by, then),
                    Step::Less(one, zero) => Way::Less(one, zero, then),
                }
            })
        }))
    }

    fn steps(
        &mut self,
        rows: &mut Vec<Row>,
        facts: usize,
        steps: &mut Vec<Step>,
        work: &mut Work,
    ) -> Result<(), Exhausted> {
        match self.how {
            How::Add => Ok(()),
            How::Square(term) => {
                let p = self.atoms.poly(term, work)?;
                let square = p.times(&p, work)?;
                steps.push(Step::First(square.clone(), square_of(p, rows.len())));
                rows.push(Row::AtLeastZero(square));
                Ok(())
            }
            How::Multiply(Some(term)) => {
                let p = self.atoms.poly(term, work)?;
                self.multiply(rows, 0, &p, steps, work)
            }
            How::Multiply(None) => {
                let other = usize::from(facts > 1);
                if let (Row::AtLeastZero(p), Row::AtLeastZero(q)) = (&rows[0], &rows[other]) {
                    let product = p.times(q, work)?;
                    rows.push(Row::AtLeastZero(product));
                    steps.push(Step::Times(0, other));
                }
                for (at, by) in [(0, other), (other, 0)] {
                    for side in self.sides(by, work)? {
                        self.multiply(rows, at, &side, steps, work)?;
                    }
                }
                // One of them is enough, so none is missed.
                self.trouble.unsigned = None;
                Ok(())
            }
            How::Divide(term) => {
                let p = self.atoms.poly(term, work)?;
                if let Some(n) = p.as_number()
                    && !n.is_zero()
                {
                    let uneven = matches!(&rows[0], Row::Zero(p)
                        if p.parts().all(|part| part.0.is_empty() || divides(&n, part.1))
                            && !divides(&n, &p.constant()));
                    if uneven && *self.claim != Formula::False {
                        self.trouble.uneven = Some(n);
                        return Ok(());
                    }
                    round(rows, &n.size(), steps, work)?;
                }
                for at in facts..rows.len() {
                    if matches!(rows[at], Row::AtLeastZero(_)) {
                        self.multiply(rows, at, &p, steps, work)?;
                    }
                }
                Ok(())
            }
        }
    }

    // The two sides of a fact.
    pub(crate) fn sides(&mut self, at: usize, work: &mut Work) -> Result<Vec<Poly>, Exhausted> {
        let mut fact = match self.facts.get(at) {
            Some(fact) => fact,
            None => return Ok(vec![]),
        };
        while let Formula::Not(inner) = fact {
            fact = inner;
        }
        let sides = match fact {
            Formula::Atomic(Atom::Equal(left, right)) => vec![left, right],
            Formula::Atomic(Atom::Predicate(term)) => term.args.iter().flatten().collect(),
            _ => vec![],
        };
        let sides = sides.into_iter().map(|side| self.atoms.poly(side, work));
        sides.collect()
    }

    // A row times a term. For `>= 0` the sign of the term must be known.
    fn multiply(
        &mut self,
        rows: &mut Vec<Row>,
        at: usize,
        by: &Poly,
        steps: &mut Vec<Step>,
        work: &mut Work,
    ) -> Result<(), Exhausted> {
        match rows[at].clone() {
            Row::Zero(p) => {
                rows.push(Row::Zero(p.times(by, work)?));
                steps.push(Step::Scale(at, by.clone()));
            }
            Row::AtLeastZero(p) => {
                for by in [by.clone(), by.negated()] {
                    let Some(sign) = known(rows, &by, steps, work)? else {
                        continue;
                    };
                    rows.push(Row::AtLeastZero(p.times(&by, work)?));
                    steps.push(Step::Times(at, sign));
                    return Ok(());
                }
                self.trouble.unsigned = Some(by.clone());
            }
            Row::NotZero(_) => (),
        }
        Ok(())
    }
}

// The row that says `p >= 0`, new if it only follows.
pub(crate) fn known(
    rows: &mut Vec<Row>,
    p: &Poly,
    steps: &mut Vec<Step>,
    work: &mut Work,
) -> Result<Option<usize>, Exhausted> {
    let same = |row: &Row| matches!(row, Row::AtLeastZero(q) if q == p);
    if let Some(at) = rows.iter().position(same) {
        return Ok(Some(at));
    }
    let end = rows.len();
    rows.push(Row::AtLeastZero(p.negated().minus(&Poly::number(1), work)?));
    let why = sum(rows, work);
    rows.pop();
    let Some(why) = why? else {
        return Ok(None);
    };
    rows.push(Row::AtLeastZero(p.clone()));
    steps.push(Step::First(p.clone(), why));
    Ok(Some(end))
}

// Why `p*p >= 0`, where `end` is the place of the next row. That row says the
// opposite. If `p >= 0`, then p times p is not negative. If `-p - 1 >= 0`, that
// times itself is not negative, and `p*p = (-p - 1)*(-p - 1) + 2*(-p - 1) + 1`.
fn square_of(p: Poly, end: usize) -> Way {
    let sum = |taken: &[(usize, i64)]| {
        let taken = taken.iter().map(|&(at, times)| (at, Int::from(times)));
        Box::new(Way::Sum(taken.collect()))
    };
    let below = Way::Times(
        end + 1,
        end + 1,
        sum(&[(end, 1), (end + 1, 2), (end + 2, 1)]),
    );
    let above = Way::Times(end + 1, end + 1, sum(&[(end, 1), (end + 2, 1)]));
    Way::First(p, Box::new([below, above]))
}

// `p >= 0`, or `p <= 0`, and `not p = 0`.
fn edge(rows: &[Row], work: &mut Work) -> Result<Option<(usize, usize)>, Exhausted> {
    fn products(p: &Poly) -> Vec<&Product> {
        p.parts().map(|part| part.0).collect()
    }
    let mut bounds = BTreeMap::<_, Vec<_>>::new();
    for (at, row) in rows.iter().enumerate() {
        if let Row::AtLeastZero(p) = row {
            work.spend(p.parts().count())?;
            bounds.entry(products(p)).or_default().push((p, at));
        }
    }
    for (at, row) in rows.iter().enumerate() {
        if let Row::NotZero(p) = row {
            work.spend(p.parts().count())?;
            let minus = p.negated();
            for &(q, bound) in bounds.get(&products(p)).into_iter().flatten() {
                work.spend(p.parts().count())?;
                if q == p || *q == minus {
                    return Ok(Some((at, bound)));
                }
            }
        }
    }
    Ok(None)
}

fn divides(by: &Int, n: &Int) -> bool {
    n.divided(by).is_some_and(|(_, rest)| rest.is_zero())
}

// `3*x <= 7` is `x <= 2`: divide the first row by the number and round.
fn round(
    rows: &mut Vec<Row>,
    by: &Int,
    steps: &mut Vec<Step>,
    work: &mut Work,
) -> Result<(), Exhausted> {
    let sides = match &rows[0] {
        Row::Zero(p) => vec![p.clone(), p.negated()],
        Row::AtLeastZero(p) => vec![p.clone()],
        Row::NotZero(_) => vec![],
    };
    for p in sides {
        let mut named = p.parts().filter(|part| !part.0.is_empty());
        if p.as_number().is_some() || by.is_unit() || !named.all(|part| divides(by, part.1)) {
            continue;
        }
        // Rounded down: only the part without atoms leaves a rest.
        let mut less = Poly::default();
        for (product, n) in p.parts() {
            let Some((n, _)) = n.divided(by) else {
                continue;
            };
            less = less.plus(&n, &Poly::single(product.clone()), work)?;
        }
        known(rows, &less, steps, work)?;
    }
    Ok(())
}
