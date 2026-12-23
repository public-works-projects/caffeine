// Solver evidence and source search both produce editable working for replay.
use caffeine_kernel::Obligation;
use num_bigint::BigInt;
use std::collections::BTreeMap;

mod decrease;
pub(super) use decrease::decrease;
mod observed;
pub(super) use observed::link_assertions;
mod polynomial;
mod search;
pub(in crate::session) mod source;

type Proof = Vec<String>;
type Weights = BTreeMap<String, BigInt>;

pub(super) fn suggest(
    goal: &Obligation,
    events: &[String],
    origins: &[String],
    mut accept: impl FnMut(&[String]) -> bool,
) -> Option<(Proof, Option<usize>)> {
    let rows = source::source_rows(goal);
    let mut names = Names { goal, next: 0 };
    let label = names.fresh();
    // Preserve the direct conflict route before trying intermediate
    // results. Native bound events have a separate bounded window.
    for (index, raw) in events
        .iter()
        .enumerate()
        .filter(|(_, raw)| {
            raw.starts_with("arithmetic ")
                && !raw.starts_with(r#"arithmetic {"kind":"derived_bound","#)
                && !raw.starts_with(r#"arithmetic {"kind":"integer_cut","#)
        })
        .take(16)
    {
        if raw.len() > 256 * 1024 {
            continue;
        }
        if let Some(lines) = observed::replay(goal, &rows, origins, raw, &label)
            && accept(&lines)
        {
            return Some((lines, Some(index)));
        }
    }
    if let Some(found) = observed::inferences(goal, &rows, origins, events, &mut accept) {
        return Some(found);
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
