//! R-TERM-05. Reparse every proposed edge, including any change to the
//! recursive component. A trial has no authority outside its checked prefix.
use super::Call;
use crate::parser::{self, Slot};
use crate::session::{arithmetic, progress};
use caffeine_kernel::{CloseCase, Obligation, close_cases, syntax::Pos};
use std::collections::BTreeSet;

pub(super) fn validate(
    source: &str,
    slot: &Slot,
    goal: &Obligation,
    name: &str,
    line: String,
    reserved: &mut BTreeSet<String>,
) -> Option<Call> {
    let mut prerequisites = Vec::new();
    let attempt = |steps: &[String]| trial(source, slot, goal, steps, &line);
    let mut outcome = attempt(&prerequisites)?;
    if let Attempt::Blocked(case) = outcome {
        let (_, statement) = case.decrease.as_ref()?;
        let claim = format!("close {statement}");
        prerequisites.push(claim.clone());
        // A successful close needs no arithmetic. Otherwise synthesize
        // direct rows from the earlier prefix, never from this instance.
        outcome = match attempt(&prerequisites) {
            Some(Attempt::Committed(facts)) => Attempt::Committed(facts),
            _ => {
                prerequisites = arithmetic::decrease(&case.goal, reserved);
                if prerequisites.is_empty() {
                    return None;
                }
                prerequisites.push(claim);
                attempt(&prerequisites)?
            }
        };
    }
    let Attempt::Committed((actual, facts)) = outcome else {
        return None;
    };
    if actual != name
        || facts.is_empty()
        || goal
            .instances
            .iter()
            .any(|(_, n, fs)| n == name && fs == &facts)
    {
        return None;
    }
    Some(Call {
        name: actual,
        line,
        facts,
        prerequisites,
    })
}

enum Attempt {
    Committed((String, Vec<caffeine_kernel::syntax::Expr>)),
    Blocked(Box<CloseCase>),
}

fn trial(
    source: &str,
    slot: &Slot,
    goal: &Obligation,
    prerequisites: &[String],
    line: &str,
) -> Option<Attempt> {
    let mut lines = prerequisites.to_vec();
    lines.push(line.into());
    let edited = parser::insert(source, slot, &lines);
    let end = slot.insert + edited.len().checked_sub(source.len())?;
    let start = slot.insert + edited.get(slot.insert..end)?.rfind(line)?;
    let inserted = |pos: Pos| parser::token_range(&edited, pos).is_some_and(|r| r.start == start);
    let doc = parser::parse(&edited).ok()?;
    let mut cases = close_cases(&doc.decls, &goal.theorem).ok()?;
    let index = cases
        .iter()
        .position(|c| c.goal.case == goal.case)
        .or_else(|| {
            progress::opened_arms(
                &doc,
                &goal.theorem,
                &cases,
                goal.case.as_deref(),
                goal.check,
            )
            .then_some(0)
        })?;
    let case = cases.swap_remove(index);
    let (prefix, rest) = case.goal.instances.split_at_checked(goal.instances.len())?;
    if prefix != goal.instances {
        return None;
    }
    if let Some((pos, name, facts)) = rest.first() {
        return inserted(*pos).then(|| Attempt::Committed((name.clone(), facts.clone())));
    }
    let (pos, _) = case.decrease.as_ref()?;
    if case.interrupted_at.is_none()
        && inserted(*pos)
        && progress::preserves_target(&doc, &goal.theorem, *pos)
    {
        return Some(Attempt::Blocked(Box::new(case)));
    }
    None
}
