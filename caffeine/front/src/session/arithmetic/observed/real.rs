//! Bind a typed Real conflict to source rows. [AletheSpec] Rule 11,
//! steps 1–5. A strict row matters only at positive weight. Never apply
//! an integer unit shift to a Real observation.
use super::super::{
    Proof,
    polynomial::Polynomial,
    real::{Fact, Relation::*, Row},
};
use super::{Rational, indexed, terms};
use caffeine_kernel::{Obligation, syntax::Expr};
use num_bigint::{BigInt, Sign};
use serde_json::Value;
use std::collections::BTreeSet;

fn decode(goal: &Obligation, terms: &[Value], input: &Value) -> Option<Row> {
    if input.get("lhs").is_some() || input.get("rhs").is_some() {
        return None;
    }
    let term = terms::read(goal, indexed(terms, input.get("atom")?)?, 16)?;
    Row::read(goal, &term, input.get("negated")?.as_bool()?)
}

// Row polynomials already contain their own positive denominator factor.
// observed = (a source_den)/(b observed_den) * source.
fn scale(observed: &Row, source: &Row) -> Option<Rational> {
    if observed.relation != source.relation || observed.poly.0.len() != source.poly.0.len() {
        return None;
    }
    let (term, a) = observed.poly.0.first_key_value()?;
    let b = source.poly.0.get(term)?;
    if observed.relation != Equal && a.sign() != b.sign() {
        return None;
    }
    for (term, n) in &observed.poly.0 {
        if n * b != source.poly.0.get(term)? * a {
            return None;
        }
    }
    Rational::new(a * &source.denominator, b * &observed.denominator)
}

fn bind<'a>(
    facts: &'a [Fact],
    origins: &[String],
    record: &Value,
    row: &Row,
) -> Option<(&'a Fact, Rational)> {
    let origin = match record.get("assertion") {
        Some(i) => Some(indexed(origins, i)?),
        None => None,
    };
    let mut matches = facts
        .iter()
        .filter(|fact| {
            origin.is_none_or(|o| {
                o == &fact.origin
                    || o.strip_prefix("Induction hypothesis ")
                        .is_some_and(|name| fact.origin.strip_prefix("Premise ") == Some(name))
            })
        })
        .filter_map(|fact| Some((fact, scale(row, &fact.row)?)));
    let result = matches.next()?;
    matches.next().is_none().then_some(result)
}

fn coefficient(weight: Rational, scale: Rational) -> Option<Rational> {
    let adjusted = Rational::new(
        weight.numerator * scale.numerator,
        weight.denominator * scale.denominator,
    )?;
    (adjusted.numerator.bits() <= 384 && adjusted.denominator.bits() <= 384).then_some(adjusted)
}

fn display(w: Rational) -> String {
    if w.denominator == BigInt::from(1) {
        w.numerator.to_string()
    } else {
        format!("{}/{}", w.numerator, w.denominator)
    }
}

fn accumulate(
    sum: &mut Polynomial,
    denominator: &mut BigInt,
    row: &Row,
    weight: &Rational,
) -> Option<()> {
    let d = &row.denominator * &weight.denominator;
    let next = &*denominator * &d;
    if next.bits() > 384 {
        return None;
    }
    *sum = sum.scale(&d)?;
    sum.add_scaled(&row.poly, &(&*denominator * &weight.numerator))?;
    *denominator = next;
    Some(())
}

pub(in crate::session::arithmetic) fn replay(
    goal: &Obligation,
    facts: &[Fact],
    origins: &[String],
    data: &Value,
    label: &str,
) -> Option<Proof> {
    if facts.is_empty() || data["kind"] != "linear_conflict" {
        return None;
    }
    let terms = data["terms"].as_array()?;
    let records = data["rows"].as_array()?;
    if !(1..=24).contains(&records.len()) {
        return None;
    }
    let mut seen = BTreeSet::new();
    let mut sum = Polynomial::default();
    let mut denominator = BigInt::from(1);
    let mut strict = false;
    let mut weights = Vec::new();
    let mut unit_goal = false;
    for record in records {
        let row = decode(goal, terms, record)?;
        let (source, scale) = bind(facts, origins, record, &row)?;
        let weight = Rational::read(record["coefficient"].as_str()?)?;
        if !seen.insert(&source.name)
            || weight.numerator.sign() == Sign::NoSign
            || (row.relation != Equal && weight.numerator.sign() == Sign::Minus)
        {
            return None;
        }
        strict |= row.relation == Strict;
        accumulate(&mut sum, &mut denominator, &row, &weight)?;
        let w = coefficient(weight, scale)?;
        let text = display(w);
        if source.name == "@goal" && text == "1" {
            unit_goal = true;
        } else {
            weights.push(format!("{text} {}", source.name));
        }
    }
    let negative = sum.offset().sign();
    if !sum.is_constant() || !(negative == Sign::Minus || strict && negative == Sign::NoSign) {
        return None;
    }
    let target = if unit_goal {
        super::super::source::rendered(goal, &goal.goal)?
    } else {
        "false".into()
    };
    (!weights.is_empty()).then(|| {
        vec![format!(
            "arith {label}: {target} by lin {}",
            weights.join(", ")
        )]
    })
}

pub(super) fn parsed(goal: &Obligation, root: &Value) -> Option<Row> {
    let (value, negated) = if let [tag, name, kind, sort, args] = root.as_array()?.as_slice()
        && tag == "app"
        && name == "not"
        && kind == 265
        && sort == "Bool"
    {
        let [atom] = args.as_array()?.as_slice() else {
            return None;
        };
        (atom, true)
    } else {
        (root, false)
    };
    let fact: Expr = terms::read(goal, value, 16)?;
    Row::read(goal, &fact, negated)
}

pub(super) fn link(
    goal: &Obligation,
    terms: &[Value],
    record: &Value,
    roots: &[Option<Row>],
) -> Option<(usize, &'static str)> {
    let row = decode(goal, terms, record)?;
    let mut matches = roots.iter().enumerate().filter_map(|(i, candidate)| {
        scale(&row, candidate.as_ref()?)?;
        Some(i)
    });
    let matched = matches.next()?;
    matches.next().is_none().then_some((matched, "normalized"))
}
