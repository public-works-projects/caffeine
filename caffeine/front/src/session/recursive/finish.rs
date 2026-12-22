//! R-TERM-05. Try a checked call as input to the arithmetic proof of
//! the original goal. Its own decrease remains a separate earlier claim.
use super::Plan;
use crate::parser::{self, Slot};
use crate::session::{arithmetic, hints};
use caffeine_kernel::{Obligation, close_cases};

pub(in crate::session) fn with_arithmetic(
    source: &str,
    slot: &Slot,
    goal: &Obligation,
    plan: &Plan,
) -> Option<hints::Proposal> {
    if !plan.numeric {
        return None;
    }
    for call in &plan.calls {
        let mut lines = call.prerequisites.clone();
        lines.push(call.line.clone());
        let Some(after) = after_call(source, slot, goal, &lines) else {
            continue;
        };
        // Solver events describe the original query. Use only source rows
        // from this new prefix when assigning numbered references.
        let proposed = arithmetic::suggest(&after, &[], &[], |working| {
            let length = lines.len();
            lines.extend_from_slice(working);
            let checked = hints::replay_lines(source, slot, &lines) == Some(true);
            lines.truncate(length);
            checked
        });
        if let Some((working, _)) = proposed {
            lines.extend(working);
            return Some(hints::Proposal {
                lines,
                aliases: vec![],
            });
        }
    }
    None
}

fn after_call(
    source: &str,
    slot: &Slot,
    goal: &Obligation,
    lines: &[String],
) -> Option<Obligation> {
    let trial = parser::insert(source, slot, lines);
    let doc = parser::parse(&trial).ok()?;
    let case = close_cases(&doc.decls, &goal.theorem)
        .ok()?
        .into_iter()
        .find(|c| c.goal.case == goal.case)?;
    let inserted = lines
        .iter()
        .filter(|line| line.starts_with("close "))
        .count();
    let expected = goal.check.map(|index| index + inserted);
    (case.interrupted_at.is_none()
        && case.decrease.is_none()
        && case.goal.check == expected
        && case.goal.goal == goal.goal
        && case.goal.instances.len() == goal.instances.len() + 1
        && case.goal.instances.starts_with(&goal.instances))
    .then_some(case.goal)
}
