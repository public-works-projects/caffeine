use super::{
    Names, Proof, Weights, linear_line,
    polynomial::Polynomial,
    source::{SourceRow, as_row, rendered},
};
use caffeine_kernel::Obligation;
use num_bigint::{BigInt, Sign};

mod derived;
mod linear;
use linear::Combination;

pub(super) fn from_source(
    goal: &Obligation,
    source: &[SourceRow],
    label: &str,
    mut names: Names<'_>,
    accept: &mut impl FnMut(&[String]) -> bool,
) -> Option<Proof> {
    if let Some(target) = as_row(goal, &goal.goal)
        && target.poly.is_constant()
        && (if target.equality {
            target.poly.offset() == 0.into()
        } else {
            !target.contradiction()
        })
        && let Some(text) = rendered(goal, &goal.goal)
    {
        let lines = vec![format!("arith {label}: {text} by norm")];
        if accept(&lines) {
            return Some(lines);
        }
    }
    let input = input_rows(source);
    if let Some(lines) = solve(&input, &[], label)
        && accept(&lines)
    {
        return Some(lines);
    }
    let consequences = derived::rows(goal, source, &mut names);
    let input: Vec<_> = input
        .into_iter()
        .chain(consequences.iter().map(|row| row.input.clone()))
        .collect();
    let lines = solve(&input, &consequences, label)?;
    accept(&lines).then_some(lines)
}

fn input_rows(source: &[SourceRow]) -> Vec<Combination> {
    let mut rows = Vec::new();
    for source in source {
        rows.push(Combination::input(
            source.name.clone(),
            source.row.poly.clone(),
            1,
        ));
        if source.row.equality
            && let Some(reverse) = source.row.poly.scale(&(-1).into())
        {
            rows.push(Combination::input(source.name.clone(), reverse, -1));
        }
    }
    rows
}

fn solve(
    input: &[Combination],
    consequences: &[derived::Consequence],
    label: &str,
) -> Option<Proof> {
    let contradiction = linear::contradiction(input)?;
    if contradiction.weights.is_empty() {
        return None;
    }
    let mut proof = consequences
        .iter()
        .filter(|row| contradiction.weights.contains_key(&row.name))
        .map(|row| row.line.clone())
        .collect::<Vec<_>>();
    proof.push(linear_line(label, "false", &contradiction.weights));
    Some(proof)
}
