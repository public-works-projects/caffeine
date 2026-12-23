//! R-ARITH-04. Reconstruct a whole-assertion rewrite against the unique
//! Parsed input. A rewritten subterm is never an additional premise.
use super::super::{Names, search, source::rendered};
use super::{BigInt, Obligation, Polynomial, Proof, SourceRow, Value, as_row, indexed, terms};

pub(in crate::session::arithmetic) fn rewrites(
    goal: &Obligation,
    sources: &[SourceRow],
    origins: &[String],
    parsed: &str,
    events: Vec<(usize, Value)>,
    accept: &mut impl FnMut(&[String]) -> bool,
) -> Option<(Proof, Option<usize>)> {
    if events.is_empty() || parsed.len() > 256 * 1024 || origins.len() > 256 {
        return None;
    }
    let parsed = serde_json::from_str::<Value>(parsed).ok()?;
    let inputs = roots(&parsed)?;
    if inputs.len() != origins.len() {
        return None;
    }
    for (index, data) in events {
        if let Some(lines) = reconstruct(goal, sources, origins, inputs, &data)
            && accept(&lines)
        {
            return Some((lines, Some(index)));
        }
    }
    None
}

fn roots(value: &Value) -> Option<&[Value]> {
    let entries = value.as_array()?.as_slice();
    match entries.split_last() {
        Some((last, terms)) if last.get("datatypes").is_some_and(Value::is_array) => Some(terms),
        _ => Some(entries),
    }
}

fn reconstruct(
    goal: &Obligation,
    sources: &[SourceRow],
    origins: &[String],
    inputs: &[Value],
    data: &Value,
) -> Option<Proof> {
    let [before, after] = roots(&data["terms"])? else {
        return None;
    };
    let index = data.get("assertion")?;
    if indexed(inputs, index)? != before
        || inputs.iter().filter(|item| *item == before).count() != 1
    {
        return None;
    }
    let origin = indexed(origins, index)?;
    let previous = as_row(goal, &terms::read(goal, before, 16)?)?;
    let mut matching = sources
        .iter()
        .filter(|s| s.name != "@goal" && s.origin == *origin && s.row == previous);
    let source = matching.next()?;
    if matching.next().is_some() || previous.poly.0.keys().any(|key| key.len() > 1) {
        return None;
    }
    let mut names = Names { goal, next: 0 };
    if previous.equality {
        if *after != serde_json::json!(["app", "false", 257, "Bool", []]) {
            return None;
        }
        return parity(source, &mut names);
    }
    let result = as_row(goal, &terms::read(goal, after, 16)?)?;
    let (rounded, divisor) = previous.poly.round()?;
    if result.equality || result.poly != rounded {
        return None;
    }
    let label = names.fresh();
    let direct = as_row(goal, &goal.goal).as_ref() == Some(&result);
    let conclusion = if direct {
        rendered(goal, &goal.goal)?
    } else {
        rounded.display(false)
    };
    let mut proof = vec![format!(
        "arith {label}: {conclusion} by round {} {divisor}",
        source.name
    )];
    if !direct {
        proof.push(search::with_bound(
            sources,
            &label,
            rounded,
            &names.fresh(),
        )?);
    }
    Some(proof)
}

// [RocqMicromega91] Rocq 9.1 Micromega, “Cutting plane proofs”.
// For p = d*q+r with 0 < r < d, floor(p/d)+floor(-p/d) = -1.
// Replay both orientations explicitly. A divisible equality gives zero.
fn parity(source: &SourceRow, names: &mut Names<'_>) -> Option<Proof> {
    let row = &source.row.poly;
    let (positive, d) = row.round()?;
    let (negative, other) = row.scale(&(-1).into())?.round()?;
    let mut sum = positive.clone();
    sum.add_scaled(&negative, &1.into())?;
    if d != other || sum != Polynomial::constant(BigInt::from(-1))? {
        return None;
    }
    let (a, b, end) = (names.fresh(), names.fresh(), names.fresh());
    let premise = &source.name;
    Some(vec![
        format!(
            "arith {a}: {} by round {premise} {d}",
            positive.display(false)
        ),
        format!(
            "arith {b}: {} by round {premise} {d}",
            negative.display(false)
        ),
        format!("arith {end}: false by lin 1 {a}, 1 {b}"),
    ])
}
