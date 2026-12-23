//! R-ARITH-08. [SMTLIBRealsInts27], Reals_Ints 2.7, :definition.
//! Use the exact typed operands and the floor interval. No inference of
//! integrality from a polynomial's coefficients or a worker annotation.
use super::{
    Result,
    budget::Budget,
    invalid,
    normalize::{self, EMBED, INT, REAL},
};
use crate::core::{BOOL, Kind, Term};

mod integral;

pub(crate) enum Conversion<'a> {
    Integral(Option<&'a Term>),
    Cast(&'a Term),
    Tighten(&'a Term),
    FloorBounds,
    FloorUnique(&'a Term, &'a Term),
}

#[derive(PartialEq, Eq, Clone, Copy)]
enum Relation {
    Eq,
    Le,
    Lt,
}
use Relation::*;

#[derive(PartialEq, Eq)]
struct Comparison<'a>(&'a Term, Relation, &'a Term);

impl<'a> Comparison<'a> {
    // Orient comparisons as a ≤ b or a < b, including negated goals.
    fn read(term: &'a Term, work: &mut Budget) -> Result<Self> {
        let mut available = normalize::MAX_ATOM_SIZE;
        normalize::measure(term, 0, &mut available, work)?;
        let negated = term.as_negation();
        let inner = negated.unwrap_or(term);
        let bad = || invalid("expected an Int or Real comparison");
        if term.sort() != BOOL || inner.sort() != BOOL {
            return Err(bad());
        }
        if let Kind::Eq(a, b) = inner.kind()
            && negated.is_none()
            && a.sort() == b.sort()
            && matches!(a.sort(), INT | REAL)
        {
            return Ok(Self(a, Eq, b));
        }
        let Kind::App(name, args) = inner.kind() else {
            return Err(bad());
        };
        let [a, b] = args.as_slice() else {
            return Err(bad());
        };
        let (domain, op) = name.split_once('.').ok_or_else(bad)?;
        if a.sort() != b.sort() || !matches!((domain, a.sort()), ("$int", INT) | ("$real", REAL)) {
            return Err(bad());
        }
        let (reverse, strict) = match op {
            "lt" => (false, true),
            "le" => (false, false),
            "gt" => (true, true),
            "ge" => (true, false),
            _ => return Err(bad()),
        };
        let flip = negated.is_some();
        let relation = if strict ^ flip { Lt } else { Le };
        Ok(if reverse ^ flip {
            Self(b, relation, a)
        } else {
            Self(a, relation, b)
        })
    }
}

fn embedded(term: &Term) -> Option<&Term> {
    if let Kind::App(name, args) = term.kind()
        && name == EMBED
        && term.sort() == REAL
        && let [n] = args.as_slice()
        && n.sort() == INT
    {
        return Some(n);
    }
    None
}

// MR-CAST, Mixed.int_eq, int_le and int_lt. Only the checked embedding
// preserves and reflects all three relations on an identical operand pair.
fn cast(ints: &Comparison<'_>, reals: &Comparison<'_>) -> bool {
    ints.1 == reals.1 && embedded(reals.0) == Some(ints.0) && embedded(reals.2) == Some(ints.2)
}

// MR-ROUND, Mixed.FloorModel.round_{ge,gt,le,lt}. A strict upper bound
// uses ceil(q) - 1, which differs from floor(q) exactly at an integer.
fn tighten(work: &mut Budget, goal: Comparison<'_>, fact: Comparison<'_>) -> Result<bool> {
    if fact.1 == Eq || goal.1 != Le || goal.0.sort() != INT {
        return Ok(false);
    }
    let (real, n, endpoint, lower) = if let Some(n) = embedded(fact.0) {
        (fact.2, n, goal.2, false)
    } else if let Some(n) = embedded(fact.2) {
        (fact.0, n, goal.0, true)
    } else {
        return Ok(false);
    };
    if n != if lower { goal.2 } else { goal.0 } {
        return Ok(false);
    }
    let (mut bound, fractional) = normalize::literal_floor(real, work)?;
    work.spend(super::budget::words(&bound))?;
    if lower && (fact.1 == Lt || fractional) {
        bound += 1;
    } else if !lower && fact.1 == Lt && !fractional {
        bound -= 1;
    }
    work.coefficient(&bound)?;
    let Kind::App(name, args) = endpoint.kind() else {
        return Ok(false);
    };
    let Some(value) = name.strip_prefix("$int.") else {
        return Ok(false);
    };
    Ok(args.is_empty() && work.number(value)? == bound)
}

fn floor_of(term: &Term) -> Option<&Term> {
    if let Kind::App(head, args) = term.kind()
        && head == "$mixed.floor"
        && term.sort() == INT
        && let [x] = args.as_slice()
        && x.sort() == REAL
    {
        return Some(x);
    }
    None
}

fn predecessor(term: &Term) -> Option<&Term> {
    if let Kind::App(head, args) = term.kind()
        && head == "$int.add"
        && term.sort() == INT
        && let [m, one] = args.as_slice()
        && m.sort() == INT
        && one.sort() == INT
        && let Kind::App(unit, empty) = one.kind()
        && unit == "$int.1"
        && empty.is_empty()
    {
        return Some(m);
    }
    None
}

// MR-FLOOR, Mixed.FloorModel. The upper endpoint is excluded even at a
// negative integer. Both bounds must refer to exactly the same x and m.
fn interval<'a>(comparison: Comparison<'a>) -> Option<(&'a Term, &'a Term)> {
    match comparison {
        Comparison(r, Lt, upper) => Some((r, predecessor(embedded(upper)?)?)),
        Comparison(lower, Le, r) => Some((r, embedded(lower)?)),
        _ => None,
    }
}

fn unique(goal: Comparison<'_>, lo: Comparison<'_>, hi: Comparison<'_>) -> bool {
    if goal.1 != Eq || lo.1 != Le || hi.1 != Lt {
        return false;
    }
    let Some((x, m)) = interval(lo) else {
        return false;
    };
    interval(hi) == Some((x, m))
        && ((floor_of(goal.0) == Some(x) && goal.2 == m)
            || (floor_of(goal.2) == Some(x) && goal.0 == m))
}

pub(super) fn check(work: &mut Budget, target: &Term, step: Conversion<'_>) -> Result<()> {
    let valid = match step {
        Conversion::Integral(fact) => return integral::check(work, target, fact),
        Conversion::Cast(fact) => {
            let goal = Comparison::read(target, work)?;
            let fact = Comparison::read(fact, work)?;
            cast(&goal, &fact) || cast(&fact, &goal)
        }
        Conversion::Tighten(fact) => {
            let goal = Comparison::read(target, work)?;
            let fact = Comparison::read(fact, work)?;
            tighten(work, goal, fact)?
        }
        Conversion::FloorBounds => {
            interval(Comparison::read(target, work)?).is_some_and(|(x, m)| floor_of(m) == Some(x))
        }
        Conversion::FloorUnique(lo, hi) => unique(
            Comparison::read(target, work)?,
            Comparison::read(lo, work)?,
            Comparison::read(hi, work)?,
        ),
    };
    if valid {
        Ok(())
    } else {
        Err(invalid(
            "the mixed arithmetic rule does not establish this comparison",
        ))
    }
}
