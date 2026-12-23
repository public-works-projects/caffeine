// Solver evidence and source search both produce editable working for replay.
use caffeine_kernel::Obligation;
use num_bigint::BigInt;
use std::collections::BTreeMap;

mod decrease;
pub(super) use decrease::decrease;
mod mixed;
mod observed;
pub(super) use observed::link_assertions;
mod polynomial;
mod real;
mod real_value;
mod search;
pub(in crate::session) mod source;
mod word;

type Proof = Vec<String>;
type Weights = BTreeMap<String, BigInt>;

pub(super) fn suggest(
    goal: &Obligation,
    events: &[String],
    origins: &[String],
    parsed: Option<&str>,
    mut accept: impl FnMut(&[String]) -> bool,
) -> Option<(Proof, Option<usize>)> {
    let rows = source::source_rows(goal);
    let mut names = Names { goal, next: 0 };
    let label = names.fresh();
    let hints = observed::Hints::read(events);
    let reals = real::facts(goal);
    for (index, data) in hints.conflicts {
        if let Some(lines) = observed::real::replay(goal, &reals, origins, &data, &label)
            && accept(&lines)
        {
            return Some((lines, Some(index)));
        }
        if let Some(lines) = observed::replay(goal, &rows, origins, &data, &label)
            && accept(&lines)
        {
            return Some((lines, Some(index)));
        }
    }
    if let Some(found) = observed::inferences(goal, &rows, origins, hints.inferences, &mut accept) {
        return Some(found);
    }
    if let Some(capture) = parsed
        && let Some(found) =
            observed::rewrites(goal, &rows, origins, capture, hints.rewrites, &mut accept)
    {
        return Some(found);
    }
    if let Some(lines) = word::propose(goal, &label)
        && accept(&lines)
    {
        return Some((lines, None));
    }
    if let Some(lines) = mixed::propose(goal, &label, &mut accept) {
        return Some((lines, None));
    }
    if let Some(lines) = real::propose(goal, &reals, &label)
        && accept(&lines)
    {
        return Some((lines, None));
    }
    if let Some(lines) = real::propose_nonlinear(goal, &reals)
        && accept(&lines)
    {
        return Some((lines, None));
    }
    search::from_source(goal, &rows, &label, names, &mut accept).map(|lines| (lines, None))
}

fn linear_line(label: &str, conclusion: &str, coefficients: &Weights) -> String {
    let references = coefficients
        .iter()
        .map(|(r, n)| format!("{n} {r}"))
        .collect::<Vec<_>>()
        .join(", ");
    format!("arith {label}: {conclusion} by lin {references}")
}

struct Names<'a> {
    goal: &'a Obligation,
    next: usize,
}

impl Names<'_> {
    fn fresh(&mut self) -> String {
        loop {
            self.next += 1;
            let name = format!("working{}", self.next);
            if !self.goal.reserved.contains(&name)
                && !self.goal.hypotheses.contains_key(&name)
                && !self.goal.locals.contains_key(&name)
            {
                return name;
            }
        }
    }
}

#[cfg(test)]
mod tests;
