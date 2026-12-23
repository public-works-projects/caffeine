use super::{
    Names, Proof, Weights, linear_line,
    polynomial::Polynomial,
    source::{Row, SourceRow, as_row, rendered},
};
use caffeine_kernel::Obligation;
use num_bigint::{BigInt, Sign};

mod chain;
mod derived;
mod division;
pub(super) mod linear;
mod multiple;
mod squares;
use linear::Combination;

pub(super) fn from_source(
    goal: &Obligation,
    source: &[SourceRow],
    label: &str,
    mut names: Names<'_>,
    accept: &mut impl FnMut(&[String]) -> bool,
) -> Option<Proof> {
    if let Some(target) = as_row(goal, &goal.goal)
        && target.proved_by_norm()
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
    if let Some(lines) = division::prove(goal, source, accept) {
        return Some(lines);
    }
    if let Some(lines) = multiple::prove(goal, source, label, accept) {
        return Some(lines);
    }
    if let Some(lines) = chain::prove(goal, source, &mut Names { goal, next: 0 })
        && accept(&lines)
    {
        return Some(lines);
    }
    let squares = squares::candidates(goal);
    if let Some(lines) = direct_squares(goal, &squares, label)
        && accept(&lines)
    {
        return Some(lines);
    }
    let consequences = derived::rows(source, &mut names, squares);
    let input: Vec<_> = input
        .into_iter()
        .chain(consequences.iter().map(|row| row.input.clone()))
        .collect();
    let lines = solve(&input, &consequences, label)?;
    accept(&lines).then_some(lines)
}

// A completed square can establish the actual mixed expression in one
// step. Sum the positive diagonal terms directly when all are squares.
fn direct_squares(
    goal: &Obligation,
    squares: &[(Polynomial, String)],
    label: &str,
) -> Option<Proof> {
    let target = as_row(goal, &goal.goal)?;
    if target.equality || target.poly.0.len() < 2 {
        return None;
    }
    let text = rendered(goal, &goal.goal)?;
    if let Some((_, factor)) = squares.iter().find(|(p, _)| p == &target.poly) {
        return Some(vec![format!("arith {label}: {text} by square {factor}")]);
    }
    let mut names = Names { goal, next: 0 };
    let mut lines = Proof::new();
    let mut weights = Weights::new();
    for (key, coefficient) in &target.poly.0 {
        if coefficient.sign() != Sign::Plus {
            return None;
        }
        if key.is_empty() {
            continue;
        }
        let (row, factor) = squares
            .iter()
            .find(|(row, _)| row.0.len() == 1 && row.0.get(key) == Some(&BigInt::from(1)))?;
        let name = names.fresh();
        lines.push(format!(
            "arith {name}: {} by square {factor}",
            row.display(false)
        ));
        weights.insert(name, coefficient.clone());
    }
    if weights.len() < 2 {
        return None;
    }
    lines.push(linear_line(&names.fresh(), &text, &weights));
    Some(lines)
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

pub(super) fn prove_bound(source: &[SourceRow], target: Row) -> Option<Weights> {
    // AR-LIN / [BrockschmidtEtAl2017], Brockschmidt et al., CADE 2017,
    // §5.1. For the integer bound p >= 0, combine ambient rows with
    // the synthetic -p-1 >= 0. A contradiction S-p-1 = c < 0 with
    // synthetic weight one yields p = S + (-c-1), a valid weakening.
    const NEGATED_ATOM: &str = "$negative_decrease_atom";
    let negative = target.negated()?;
    let mut input = input_rows(source);
    input.push(Combination::input(NEGATED_ATOM.into(), negative.poly, 1));
    let mut weights = linear::contradiction(&input)?.weights;
    if weights.remove(NEGATED_ATOM)? != BigInt::from(1) || weights.is_empty() {
        return None;
    }
    Some(weights)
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

// Attribute a refutation to a recovered row only if the checked
// combination uses it. Other contradictions belong to local search.
pub(super) fn with_bound(
    sources: &[SourceRow],
    label: &str,
    row: Polynomial,
    final_label: &str,
) -> Option<String> {
    let mut input = input_rows(sources);
    input.push(Combination::input(label.to_owned(), row, 1));
    let contradiction = linear::contradiction(&input)?;
    contradiction
        .weights
        .contains_key(label)
        .then(|| linear_line(final_label, "false", &contradiction.weights))
}
