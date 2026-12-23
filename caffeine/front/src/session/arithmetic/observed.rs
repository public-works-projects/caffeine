use super::{
    Proof,
    polynomial::{Polynomial, gcd, number},
    source::{Row, SourceRow, as_row, sort},
};
use caffeine_kernel::{Obligation, syntax::Expr};
use num_bigint::{BigInt, Sign};
use serde_json::Value;
use std::collections::BTreeMap;

mod inference;
pub(super) use inference::inferences;
mod links;
pub(super) mod real;
mod rewrite;
pub(super) use rewrite::rewrites;
mod terms;
pub(in crate::session) use links::link_assertions;

// Independent windows prevent a long sequence of one kind from
// displacing the others. Read the raw payload once, before display links.
#[derive(Default)]
pub(super) struct Hints {
    pub(super) conflicts: Vec<(usize, Value)>,
    pub(super) inferences: Vec<(usize, Value)>,
    pub(super) rewrites: Vec<(usize, Value)>,
}

impl Hints {
    pub(super) fn read(events: &[String]) -> Self {
        let mut hints = Self::default();
        for (index, raw) in events.iter().enumerate() {
            let Some(text) = raw.strip_prefix("arithmetic ") else {
                continue;
            };
            if text.len() > 256 * 1024 {
                continue;
            }
            let Ok(data) = serde_json::from_str::<Value>(text) else {
                continue;
            };
            let window = match data["kind"].as_str() {
                Some("linear_conflict") => &mut hints.conflicts,
                Some("derived_bound" | "integer_cut") => &mut hints.inferences,
                Some("rewrite") => &mut hints.rewrites,
                _ => continue,
            };
            if window.len() < 16 {
                window.push((index, data));
            }
        }
        hints
    }
}

pub(super) fn replay(
    goal: &Obligation,
    sources: &[SourceRow],
    origins: &[String],
    data: &Value,
    label: &str,
) -> Option<Proof> {
    if data["kind"] != "linear_conflict" {
        return None;
    }
    let terms = data["terms"].as_array()?;
    let rows = data["rows"].as_array()?;
    if !(1..=24).contains(&rows.len()) {
        return None;
    }
    let weighted = rows
        .iter()
        .map(|record| bind(goal, sources, origins, terms, record))
        .collect::<Option<Vec<_>>>()?;
    let (coefficients, sum) = combine(weighted)?;
    if coefficients.is_empty() || !sum.contradiction() {
        return None;
    }
    Some(vec![super::linear_line(label, "false", &coefficients)])
}

fn combine(weighted: Vec<(&SourceRow, BigInt, BigInt)>) -> Option<(super::Weights, Row)> {
    let denominator = weighted.iter().try_fold(BigInt::from(1), |d, (_, n, b)| {
        let next = if n.sign() == Sign::NoSign {
            d
        } else {
            (&d / gcd(d.clone(), b.clone())) * b
        };
        (next.bits() <= 384).then_some(next)
    })?;
    let mut coefficients: BTreeMap<String, BigInt> = BTreeMap::new();
    let mut poly = Polynomial::default();
    let mut equality = true;
    for (source, n, divisor) in weighted {
        if n.sign() == Sign::NoSign {
            continue;
        }
        let factor = n * (&denominator / divisor);
        poly.add_scaled(&source.row.poly, &factor)?;
        *coefficients.entry(source.name.clone()).or_default() += factor;
        equality &= source.row.equality;
    }
    coefficients.retain(|_, n| n.sign() != Sign::NoSign);
    let sum = Row { poly, equality };
    Some((coefficients, sum))
}

fn bind<'a>(
    goal: &Obligation,
    sources: &'a [SourceRow],
    origins: &[String],
    terms: &[Value],
    record: &Value,
) -> Option<(&'a SourceRow, BigInt, BigInt)> {
    let row = decode(goal, terms, record)?;
    let weight = Rational::read(record.get("coefficient")?.as_str()?)?;
    if !row.equality && weight.numerator.sign() == Sign::Minus {
        return None;
    }
    let (source, scale) = match_source(sources, origins, record, &row)?;
    let weight = Rational::new(
        weight.numerator * scale.numerator,
        weight.denominator * scale.denominator,
    )?;
    Some((source, weight.numerator, weight.denominator))
}

fn match_source<'a>(
    sources: &'a [SourceRow],
    origins: &[String],
    record: &Value,
    row: &Row,
) -> Option<(&'a SourceRow, Rational)> {
    let origin = match record.get("assertion") {
        Some(index) => Some(indexed(origins, index)?.as_str()),
        None => None,
    };
    for source in sources {
        let induction = source.origin.strip_prefix("Premise ").is_some_and(|n| {
            origin.and_then(|o| o.strip_prefix("Induction hypothesis ")) == Some(n)
        });
        if origin.is_some_and(|origin| origin != source.origin) && !induction {
            continue;
        }
        if let Some(scale) = proportional(row, &source.row) {
            return Some((source, scale));
        }
    }
    None
}

fn indexed<'a, T>(items: &'a [T], index: &Value) -> Option<&'a T> {
    items.get(usize::try_from(index.as_u64()?).ok()?)
}

fn decode(goal: &Obligation, values: &[Value], record: &Value) -> Option<Row> {
    let read = |index| terms::read(goal, indexed(values, index)?, 16);
    let (fact, negated) = if let Some(index) = record.get("atom") {
        if record.get("lhs").is_some() || record.get("rhs").is_some() {
            return None;
        }
        (read(index)?, record.get("negated")?.as_bool()?)
    } else {
        if record.get("negated").is_some() {
            return None;
        }
        let lhs = read(record.get("lhs")?)?;
        let rhs = read(record.get("rhs")?)?;
        if sort(goal, &lhs)? != "Int" || sort(goal, &rhs)? != "Int" {
            return None;
        }
        (Expr::Eq(Box::new(lhs), Box::new(rhs)), false)
    };
    let row = as_row(goal, &fact)?;
    if negated { row.negated() } else { Some(row) }
}

struct Rational {
    numerator: BigInt,
    denominator: BigInt,
}

impl Rational {
    fn read(raw: &str) -> Option<Self> {
        let (numerator, denominator) = raw.split_once('/').unwrap_or((raw, "1"));
        Self::new(number(numerator)?, number(denominator)?)
    }

    fn new(mut numerator: BigInt, mut denominator: BigInt) -> Option<Self> {
        match denominator.sign() {
            Sign::NoSign => return None,
            Sign::Minus => {
                numerator = -numerator;
                denominator = -denominator;
            }
            Sign::Plus => (),
        }
        let divisor = gcd(numerator.clone(), denominator.clone());
        Some(Self {
            numerator: numerator / &divisor,
            denominator: denominator / divisor,
        })
    }
}

fn proportional(observed: &Row, source: &Row) -> Option<Rational> {
    if observed.equality != source.equality || observed.poly.0.len() != source.poly.0.len() {
        return None;
    }
    let (term, n) = observed.poly.0.first_key_value()?;
    let scale = Rational::new(n.clone(), source.poly.0.get(term)?.clone())?;
    if !observed.equality && scale.numerator.sign() != Sign::Plus {
        return None;
    }
    observed
        .poly
        .0
        .iter()
        .all(|(term, seen)| {
            source
                .poly
                .0
                .get(term)
                .is_some_and(|from| seen * &scale.denominator == from * &scale.numerator)
        })
        .then_some(scale)
}
