//! R-TERM-05. Try a checked call as input to the arithmetic proof of
//! the original goal. Its own decrease remains a separate earlier claim.
use super::Plan;
use crate::parser::{self, Slot};
use crate::session::{arithmetic, hints};
use crate::trace::Trace;
use caffeine_kernel::{Obligation, close_cases};
use serde_json::json;

pub(in crate::session) fn with_arithmetic(
    source: &str,
    slot: &Slot,
    goal: &Obligation,
    plan: &Plan,
    trace: &Trace,
) -> Option<hints::Proposal> {
    if !plan.numeric {
        return None;
    }
    for call in &plan.calls {
        let step = trace.start(
            "recursive_arithmetic",
            json!({"source": "checked_call", "call": call.line}),
        );
        let mut lines = call.prerequisites.clone();
        lines.push(call.line.clone());
        let replay = trace.start("recursive_replay", json!({"stage": "after_call"}));
        let after = after_call(source, slot, goal, &lines);
        replay.finish(if after.is_some() { "ok" } else { "rejected" }, json!({}));
        let Some(after) = after else {
            step.finish("rejected", json!({"reason": "changed_prefix"}));
            continue;
        };
        // Solver events describe the original query. Use only source rows
        // from this new prefix when assigning numbered references.
        if let Some(working) = source_working(source, slot, &after, &mut lines, trace) {
            lines.extend(working);
            step.finish("accepted", json!({"lines": lines}));
            return Some(hints::Proposal {
                lines,
                aliases: vec![],
            });
        }
        step.finish("abandoned", json!({"reason": "no_working"}));
    }
    None
}

pub(super) fn source_working(
    source: &str,
    slot: &Slot,
    goal: &Obligation,
    prefix: &mut Vec<String>,
    trace: &Trace,
) -> Option<Vec<String>> {
    let search = trace.start(
        "recursive_arithmetic_search",
        json!({"source": "local_rows"}),
    );
    let mut attempted = 0;
    let proposed = arithmetic::suggest(goal, &[], &[], None, |working| {
        attempted += 1;
        let step = trace.start("recursive_arithmetic_replay", json!({"working": working}));
        let length = prefix.len();
        prefix.extend_from_slice(working);
        let checked = hints::replay_lines(source, slot, prefix) == Some(true);
        prefix.truncate(length);
        step.finish(if checked { "ok" } else { "rejected" }, json!({}));
        checked
    });
    search.cost(json!({"attempted": attempted}));
    search.finish(
        if proposed.is_some() {
            "ok"
        } else {
            "abandoned"
        },
        json!({}),
    );
    proposed.map(|(working, _)| working)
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
