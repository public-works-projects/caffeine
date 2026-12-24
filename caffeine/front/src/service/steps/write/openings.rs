//! R-STEPS-16/25. [Pfenning2023NaturalDeduction], p. 4. Open a condition
//! only on the path to the conclusion it guards. Each leaf gets a fresh
//! forward search. Only replay can confirm placements of the merged text.
use super::{Formula, Instance, Line, Outcome, Result, Task, Trace, flat};
use serde_json::json;
use std::borrow::Cow;

struct Leaf<'p, 'a> {
    path: Vec<&'p Formula<'a>>,
    goal: Cow<'p, Formula<'a>>,
}

fn split<'p, 'a>(
    f: &'p Formula<'a>,
    path: &mut Vec<&'p Formula<'a>>,
    leaves: &mut Vec<Leaf<'p, 'a>>,
) -> Result<()> {
    if leaves.len() >= 16 || path.len() > 40 {
        return Err("The writer reached its branch or opening depth limit".into());
    }
    match f {
        Formula::And(parts) => {
            for part in parts {
                split(part, path, leaves)?;
            }
        }
        Formula::Implies(h, tail) if f.lem_pivot().is_none() => {
            path.push(h);
            split(tail, path, leaves)?;
            path.pop();
        }
        Formula::Iff(a, b) => {
            for (h, tail) in [(a, b), (b, a)] {
                let direction = Formula::Implies(h.clone(), tail.clone());
                if direction.lem_pivot().is_some() {
                    if leaves.len() >= 16 {
                        return Err("The writer reached its branch limit".into());
                    }
                    leaves.push(Leaf {
                        path: path.clone(),
                        goal: Cow::Owned(direction),
                    });
                } else {
                    path.push(h);
                    split(tail, path, leaves)?;
                    path.pop();
                }
            }
        }
        _ => leaves.push(Leaf {
            path: path.clone(),
            goal: Cow::Borrowed(f),
        }),
    }
    Ok(())
}

pub(super) fn plan<'a>(
    task: &Task<'_, 'a>,
    entries: &[Instance<'a>],
    trace: &Trace,
) -> Result<Option<Vec<Line>>> {
    let mut leaves = vec![];
    split(task.goal, &mut vec![], &mut leaves)?;
    if leaves
        .iter()
        .all(|leaf| leaf.path.is_empty() && leaf.goal.lem_pivot().is_none())
    {
        return Ok(None);
    }
    let mut openings = vec![];
    let mut proofs = vec![];
    let mut remaining = caffeine_steps::MAX_SOURCE_BYTES * 4;
    for leaf in leaves {
        let mut facts = task.facts.to_vec();
        for h in &leaf.path {
            facts.extend(h.parts().into_iter().cloned());
        }
        let branch = Task {
            facts: &facts,
            goal: &leaf.goal,
            ..*task
        };
        let step = trace.start(
            "steps_branch",
            json!({
                "goal":leaf.goal.to_string(),
                "assumptions":leaf.path.iter().map(ToString::to_string).collect::<Vec<_>>()
            }),
        );
        let lines = match flat(&branch, entries, trace) {
            Ok(Outcome::Solved(lines)) => lines,
            Ok(Outcome::Blocked(why)) => {
                step.finish("open", json!({"reason":why}));
                return Ok(None);
            }
            Err(why) => {
                step.finish("limit", json!({"reason":why}));
                return Err(why);
            }
        };
        step.finish("derived", json!({"lines":lines.len()}));
        for line in &lines {
            let size = line.text.len()
                + line.observed.to_string().len()
                + line.premises.iter().map(String::len).sum::<usize>();
            remaining = remaining
                .checked_sub(size)
                .ok_or("The writer reached its branch storage limit")?;
        }
        openings.push(leaf.path.into_iter());
        proofs.push(lines.into_iter());
    }
    // Opening identity is Formula equality, including conjunction association.
    // Derivations, in contrast, must retain exact written occurrence shapes.
    let mut lines: Vec<_> = merge(openings, |a, b| a == b)
        .into_iter()
        .map(|h| Line::framing("assume", h.to_string()))
        .collect();
    lines.extend(merge(proofs, |a, b| a.text == b.text));
    Ok(Some(lines))
}

// A single written line can land in several places. Coalesce only equal
// next steps, so every path remains a subsequence, even for P,Q and Q,P.
fn merge<T>(mut paths: Vec<std::vec::IntoIter<T>>, same: impl Fn(&T, &T) -> bool) -> Vec<T> {
    let mut output = vec![];
    while let Some((first, rest)) = paths.split_first_mut() {
        if let Some(line) = first.next() {
            for other in rest {
                if other.as_slice().first().is_some_and(|l| same(l, &line)) {
                    other.next();
                }
            }
            output.push(line);
        } else {
            paths.remove(0);
        }
    }
    output
}
