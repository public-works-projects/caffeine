//! The only place that calls a statement about whole numbers true.
//!
//! To see that facts give a claim, suppose them and that the claim is false.
//! That is a list of rows, `p >= 0`, `p = 0` or `not p = 0`, each with a
//! polynomial p. Over whole numbers `not p >= 0` is `-p - 1 >= 0`. A `Way`
//! may add rows that follow, and must end in a sum that cannot be.
use crate::int::Int;
use crate::poly::{Atoms, Poly};
use crate::{Exhausted, Work};
use caffeine_language::syntax::{Atom, Formula, Term};

#[derive(Clone, Debug)]
pub enum Row {
    AtLeastZero(Poly),
    Zero(Poly),
    NotZero(Poly),
}

/// What to do with the rows. Rows are counted from 0, new ones at the end.
#[derive(Debug)]
pub enum Way {
    /// `not p = 0`: once with `p <= -1`, once with `p >= 1`.
    Split(usize, Box<[Self; 2]>),
    /// `p >= 0`, because its opposite cannot be. Then go on.
    First(Poly, Box<[Self; 2]>),
    /// The product of two rows `>= 0`. Then go on.
    Times(usize, usize, Box<Self>),
    /// A row `= 0` times anything. Then go on.
    Scale(usize, Poly, Box<Self>),
    /// A row less a row `= 0`. Then go on.
    Less(usize, usize, Box<Self>),
    /// `p*p >= 0`. Then go on.
    Square(Poly, Box<Self>),
    /// These rows, each taken so often, add up to something impossible.
    Sum(Vec<(usize, Int)>),
}

/// A statement that holds for all whole numbers. Only `prove` makes one.
pub struct Truth<'a>(Formula<'a>);

impl<'a> Truth<'a> {
    pub fn formula(self) -> Formula<'a> {
        self.0
    }
}

/// One part of a claim, turned into rows. The first ones are the facts.
pub struct Question {
    pub rows: Vec<Row>,
    pub facts: usize,
}

/// Why there is no answer.
pub enum Refused {
    /// Something in it is not a comparison of whole numbers.
    Foreign,
    /// This part of the claim was not reached.
    Part(usize),
    Limit,
}

impl From<Exhausted> for Refused {
    fn from(_: Exhausted) -> Self {
        Self::Limit
    }
}

/// Whether a term is a whole number. The caller knows its type.
pub type Whole<'p, 'a> = &'p dyn Fn(&Term<'a>) -> bool;

/// `facts implies claim`, if the ways that `find` gives lead there.
pub fn prove<'a>(
    facts: &[Formula<'a>],
    claim: &Formula<'a>,
    whole: Whole<'_, 'a>,
    atoms: &mut Atoms<'a>,
    work: &mut Work,
    mut find: impl FnMut(&Question, &mut Atoms<'a>, &mut Work) -> Result<Option<Way>, Exhausted>,
) -> Result<Truth<'a>, Refused> {
    for (at, question) in questions(facts, claim, whole, atoms, work)?
        .into_iter()
        .enumerate()
    {
        let way = find(&question, atoms, work)?.ok_or(Refused::Part(at))?;
        let mut rows = question.rows;
        if !impossible(&mut rows, &way, work)? {
            return Err(Refused::Part(at));
        }
    }
    let claim = claim.clone();
    Ok(Truth(match facts {
        [] => claim,
        [one] => Formula::Implies(Box::new(one.clone()), Box::new(claim)),
        _ => Formula::Implies(Box::new(Formula::And(facts.to_vec())), Box::new(claim)),
    }))
}

/// The rows for each part of the claim.
pub fn questions<'a>(
    facts: &[Formula<'a>],
    claim: &Formula<'a>,
    whole: Whole<'_, 'a>,
    atoms: &mut Atoms<'a>,
    work: &mut Work,
) -> Result<Vec<Question>, Refused> {
    let mut known = Rows {
        rows: vec![],
        whole,
        atoms,
        work,
    };
    for fact in facts {
        known.suppose(fact, true)?;
    }
    let known = known.rows;
    let mut parts = vec![];
    // A claim with `and` or `iff` is one question for each part.
    let mut open = vec![claim.clone()];
    while let Some(part) = open.pop() {
        match part {
            Formula::And(inner) => open.extend(inner.into_iter().rev()),
            Formula::Iff(left, right) => {
                open.push(Formula::Implies(right.clone(), left.clone()));
                open.push(Formula::Implies(left, right));
            }
            part => parts.push(part),
        }
    }
    let mut all = vec![];
    for part in parts {
        let mut rows = Rows {
            rows: known.clone(),
            whole,
            atoms,
            work,
        };
        rows.suppose(&part, false)?;
        all.push(Question {
            rows: rows.rows,
            facts: known.len(),
        });
    }
    Ok(all)
}

struct Rows<'p, 'a> {
    rows: Vec<Row>,
    whole: Whole<'p, 'a>,
    atoms: &'p mut Atoms<'a>,
    work: &'p mut Work,
}

impl<'a> Rows<'_, 'a> {
    // Suppose the formula, or that it is false. Only what gives plain rows,
    // never a choice between rows.
    fn suppose(&mut self, formula: &Formula<'a>, holds: bool) -> Result<(), Refused> {
        match (formula, holds) {
            (Formula::Atomic(atom), _) => self.compare(atom, holds),
            (Formula::Not(inner), _) => self.suppose(inner, !holds),
            (Formula::And(parts), true) | (Formula::Or(parts), false) => {
                parts.iter().try_for_each(|part| self.suppose(part, holds))
            }
            (Formula::Implies(head, tail), false) => {
                self.suppose(head, true)?;
                self.suppose(tail, false)
            }
            (Formula::False, false) => Ok(()),
            (Formula::False, true) => {
                self.rows.push(Row::AtLeastZero(Poly::number(-1)));
                Ok(())
            }
            _ => Err(Refused::Foreign),
        }
    }

    fn compare(&mut self, atom: &Atom<'a>, holds: bool) -> Result<(), Refused> {
        let (sign, left, right) = match atom {
            Atom::Equal(left, right) => ("=", left, right),
            Atom::Predicate(Term {
                name,
                args: Some(args),
                ..
            }) if let [left, right] = args.as_slice() => (name.text(), left, right),
            _ => return Err(Refused::Foreign),
        };
        if !matches!(sign, "=" | "<=" | "<" | ">=" | ">")
            || !(self.whole)(left)
            || !(self.whole)(right)
        {
            return Err(Refused::Foreign);
        }
        let (left, right) = (
            self.atoms.poly(left, self.work)?,
            self.atoms.poly(right, self.work)?,
        );
        // `low <= high`, or `low < high`.
        let (low, high, less) = match (sign, holds) {
            ("=", true) => {
                self.rows.push(Row::Zero(left.minus(&right, self.work)?));
                return Ok(());
            }
            ("=", false) => {
                self.rows.push(Row::NotZero(left.minus(&right, self.work)?));
                return Ok(());
            }
            ("<=", true) => (left, right, false),
            ("<=", false) => (right, left, true),
            ("<", true) => (left, right, true),
            ("<", false) => (right, left, false),
            (">=", true) => (right, left, false),
            (">=", false) => (left, right, true),
            (">", true) => (right, left, true),
            (">", false) => (left, right, false),
            _ => return Err(Refused::Foreign),
        };
        let gap = high.minus(&low, self.work)?;
        let gap = match less {
            true => below(&gap, self.work)?,
            false => gap,
        };
        self.rows.push(Row::AtLeastZero(gap));
        Ok(())
    }
}

// `p - 1`
fn below(p: &Poly, work: &mut Work) -> Result<Poly, Exhausted> {
    p.minus(&Poly::number(1), work)
}

// Whether the rows cannot all hold. What is added is taken away again.
fn impossible(rows: &mut Vec<Row>, way: &Way, work: &mut Work) -> Result<bool, Exhausted> {
    let count = rows.len();
    let result = follow(rows, way, work);
    rows.truncate(count);
    result
}

fn with(rows: &mut Vec<Row>, row: Row, way: &Way, work: &mut Work) -> Result<bool, Exhausted> {
    rows.push(row);
    let result = impossible(rows, way, work);
    rows.pop();
    result
}

fn follow(rows: &mut Vec<Row>, way: &Way, work: &mut Work) -> Result<bool, Exhausted> {
    work.spend(1)?;
    match way {
        Way::Split(at, sides) => {
            let Some(Row::NotZero(p)) = rows.get(*at) else {
                return Ok(false);
            };
            let (low, high) = (below(&p.negated(), work)?, below(p, work)?);
            Ok(with(rows, Row::AtLeastZero(low), &sides[0], work)?
                && with(rows, Row::AtLeastZero(high), &sides[1], work)?)
        }
        Way::First(p, ways) => {
            let opposite = below(&p.negated(), work)?;
            Ok(with(rows, Row::AtLeastZero(opposite), &ways[0], work)?
                && with(rows, Row::AtLeastZero(p.clone()), &ways[1], work)?)
        }
        Way::Times(one, other, then) => {
            let (Some(Row::AtLeastZero(p)), Some(Row::AtLeastZero(q))) =
                (rows.get(*one), rows.get(*other))
            else {
                return Ok(false);
            };
            let product = p.times(q, work)?;
            with(rows, Row::AtLeastZero(product), then, work)
        }
        Way::Scale(at, by, then) => {
            let Some(Row::Zero(p)) = rows.get(*at) else {
                return Ok(false);
            };
            let product = p.times(by, work)?;
            with(rows, Row::Zero(product), then, work)
        }
        Way::Less(at, zero, then) => {
            let (Some(row), Some(Row::Zero(q))) = (rows.get(*at), rows.get(*zero)) else {
                return Ok(false);
            };
            let row = match row {
                Row::AtLeastZero(p) => Row::AtLeastZero(p.minus(q, work)?),
                Row::Zero(p) => Row::Zero(p.minus(q, work)?),
                Row::NotZero(_) => return Ok(false),
            };
            with(rows, row, then, work)
        }
        Way::Square(p, then) => {
            let square = p.times(p, work)?;
            with(rows, Row::AtLeastZero(square), then, work)
        }
        Way::Sum(taken) => adds_up(rows, taken, work),
    }
}

// The sum of the rows is a number: below zero, or if every row is `= 0`,
// anything but zero.
fn adds_up(rows: &[Row], taken: &[(usize, Int)], work: &mut Work) -> Result<bool, Exhausted> {
    let mut sum = Poly::default();
    let mut equal = true;
    for (at, times) in taken {
        let p = match rows.get(*at) {
            Some(Row::Zero(p)) => p,
            Some(Row::AtLeastZero(p)) if !times.is_negative() => {
                equal = false;
                p
            }
            _ => return Ok(false),
        };
        sum = sum.plus(times, p, work)?;
    }
    let Some(n) = sum.as_number() else {
        return Ok(false);
    };
    Ok(n.is_negative() || equal && !n.is_zero())
}
