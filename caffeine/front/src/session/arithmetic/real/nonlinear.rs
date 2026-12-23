//! RR-POLY and R-ARITH-05. [RocqMicromega91], nra, motivates deriving
//! a small set of sign facts before linear elimination over monomials.
//! These rows come from source syntax and visible facts. The caller must
//! replay the complete edit with the independent kernel.
mod candidates;
mod text;

use super::{Equal, Fact, Row, Strict, Weak, linear, rendered};
use crate::session::arithmetic::{Names, Proof, polynomial::gcd, real_value::weight};
use caffeine_kernel::Obligation;
use num_bigint::{BigInt, Sign};

const MAX_INPUTS: usize = 96;

struct Candidate {
    row: Row,
    rule: String,
}

impl Candidate {
    fn line(&self, label: &str) -> Option<String> {
        let row = text::row(&self.row)?;
        Some(format!("arith {label}: {row} by {}", self.rule))
    }
}

pub(in crate::session::arithmetic) fn propose(goal: &Obligation, facts: &[Fact]) -> Option<Proof> {
    let target = Row::read(goal, &goal.goal, false)?;
    let derived = candidates::generate(&target, facts);
    if derived.is_empty() {
        return None;
    }
    let mut names = Names { goal, next: 0 };
    if target.relation == Equal {
        return equality(goal, &target, &derived, &mut names);
    }
    refute(facts, &derived, &mut names)
}

fn equality(
    goal: &Obligation,
    target: &Row,
    derived: &[Candidate],
    names: &mut Names<'_>,
) -> Option<Proof> {
    for candidate in derived {
        let Some((n, d)) = equality_weight(target, &candidate.row) else {
            continue;
        };
        let label = names.fresh();
        let Some(line) = candidate.line(&label) else {
            continue;
        };
        let result = rendered(goal, &goal.goal)?;
        let weight = weight(&n, &d);
        return Some(vec![
            line,
            format!("arith {}: {result} by lin {weight} {label}", names.fresh()),
        ]);
    }
    None
}

fn equality_weight(target: &Row, source: &Row) -> Option<(BigInt, BigInt)> {
    if source.relation != Equal || source.poly.0.len() != target.poly.0.len() {
        return None;
    }
    let (term, desired) = target.poly.0.first_key_value()?;
    let actual = source.poly.0.get(term)?;
    if !target.poly.0.iter().all(|(key, value)| {
        source
            .poly
            .0
            .get(key)
            .is_some_and(|c| value * actual == c * desired)
    }) {
        return None;
    }
    let mut n = desired * &source.denominator;
    let mut d = actual * &target.denominator;
    if d.sign() == Sign::Minus {
        n = -n;
        d = -d;
    }
    let common = gcd(n.clone(), d.clone());
    let (n, d) = (n / &common, d / common);
    (n.bits() <= 384 && d.bits() <= 384).then_some((n, d))
}

fn refute(facts: &[Fact], derived: &[Candidate], names: &mut Names<'_>) -> Option<Proof> {
    let mut inputs = Vec::new();
    for fact in facts {
        fact.row.inputs(&fact.name, &mut inputs)?;
    }
    for (i, candidate) in derived.iter().enumerate() {
        if inputs.len() + 2 > MAX_INPUTS {
            break;
        }
        candidate
            .row
            .inputs(&format!("$real.derived.{i}"), &mut inputs)?;
    }
    let mut weights = linear::contradiction(&inputs)?.weights;
    let mut lines = Vec::new();
    for (i, candidate) in derived.iter().enumerate() {
        if let Some(weight) = weights.remove(&format!("$real.derived.{i}")) {
            let label = names.fresh();
            lines.push(candidate.line(&label)?);
            weights.insert(label, weight);
        }
    }
    if lines.is_empty() {
        return None;
    }
    let unit = 1.into();
    let scale = weights.get("@goal").unwrap_or(&unit);
    let terms = weights
        .iter()
        .map(|(label, w)| format!("{} {label}", weight(w, scale)));
    lines.push(format!(
        "arith {}: false by lin {}",
        names.fresh(),
        terms.collect::<Vec<_>>().join(", ")
    ));
    Some(lines)
}
