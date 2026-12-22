//! Advisory matches only. Reparse and replay every proposed source edit.
use crate::parser::{self, Document, Slot};
use caffeine_discovery::SExpr;
use caffeine_kernel::{
    Obligation, close_cases,
    syntax::{DeclKind, Pos, ProofKind, ProofLine, Use},
};
use std::collections::{BTreeMap, BTreeSet};

mod bindings;
mod candidates;
mod partial;
mod terms;
#[cfg(test)]
mod tests;

use bindings::{Evidence, Kind, decode, ordered};
use candidates::{Candidate, Candidates};

pub type Order = BTreeMap<String, Vec<String>>;
/// Exact global fact IDs sent to Z3, grouped by their source allow name.
pub type Allowed = BTreeMap<String, Vec<String>>;

#[derive(Debug, PartialEq, Eq)]
pub struct EventDrop {
    pub index: usize,
    pub reason: &'static str,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Proposal {
    pub lines: Vec<String>,
    pub aliases: Vec<String>,
}

#[derive(Debug, Default)]
pub struct Search {
    pub proposal: Option<Proposal>,
    pub unused_allows: Option<Vec<(Pos, String)>>,
    pub unused_events: Vec<EventDrop>,
    pub untranslatable_events: Vec<EventDrop>,
}

impl Search {
    fn unused(&mut self, indices: impl IntoIterator<Item = usize>, reason: &'static str) {
        self.unused_events
            .extend(indices.into_iter().map(|index| EventDrop { index, reason }));
    }

    fn untranslatable(&mut self, indices: impl IntoIterator<Item = usize>, reason: &'static str) {
        self.untranslatable_events
            .extend(indices.into_iter().map(|index| EventDrop { index, reason }));
    }
}

fn existing_uses<'a>(doc: &'a Document, goal: &Obligation) -> Option<Vec<&'a Use>> {
    let d = doc.decls.iter().find(|d| d.name == goal.theorem)?;
    let DeclKind::Theorem { proof, .. } = &d.kind else {
        return None;
    };
    let proof = proof.body();
    if let ProofKind::Guarded {
        prefix, test, arms, ..
    } = &proof.kind
    {
        let Some(arm) = goal.case.as_deref() else {
            return uses_before(prefix, goal.check);
        };
        let index = (0..arms.len()).find(|&i| test.arm_name(i).as_deref() == Some(arm))?;
        let ProofKind::Close { lines, .. } = &arms.get(index)?.proof.kind else {
            return None;
        };
        let mut uses = uses_before(prefix, None)?;
        uses.extend(uses_before(lines, goal.check)?);
        return Some(uses);
    }
    let proof =
        if let ProofKind::Induction { cases, .. } | ProofKind::Match { cases, .. } = &proof.kind {
            &cases
                .iter()
                .find(|c| Some(&c.constructor) == goal.case.as_ref())?
                .proof
        } else {
            proof
        };
    if let ProofKind::Close { lines, .. } = &proof.kind {
        uses_before(lines, goal.check)
    } else {
        None
    }
}

fn uses_before(lines: &[ProofLine], check: Option<usize>) -> Option<Vec<&Use>> {
    let end = match check {
        Some(check) => {
            lines
                .iter()
                .enumerate()
                .filter(|(_, line)| matches!(line, ProofLine::Check { .. }))
                .nth(check)?
                .0
        }
        None => lines.len(),
    };
    Some(lines[..end].iter().filter_map(ProofLine::as_use).collect())
}

fn replay(source: &str, slot: &Slot, candidates: &[Candidate]) -> Option<bool> {
    let lines = candidates
        .iter()
        .flat_map(|item| item.prerequisites.iter().chain([&item.line]).cloned())
        .collect::<Vec<_>>();
    replay_lines(source, slot, &lines)
}

pub(super) fn replay_lines(source: &str, slot: &Slot, lines: &[String]) -> Option<bool> {
    let text = parser::insert(source, slot, lines);
    let doc = parser::parse(&text).ok()?;
    let cases = close_cases(&doc.decls, &slot.theorem).ok()?;
    let progress = super::progress::after(
        &doc,
        &slot.theorem,
        &cases,
        slot.case.as_deref(),
        slot.check,
        &text,
        slot.insert..slot.insert + text.len().checked_sub(source.len())?,
    )?;
    Some(!matches!(progress, super::progress::Progress::Pending))
}

pub fn complete_without_search(source: &str, slot: &Slot) -> bool {
    replay(source, slot, &[]) == Some(true)
}

fn reachable<'a>(
    events: &'a [String],
    hints: &Candidates<'_>,
    search: &mut Search,
) -> Vec<Evidence<'a>> {
    let mut reachable = Vec::new();
    for (index, raw) in events.iter().enumerate() {
        match decode(index, raw) {
            Ok(Some(item)) if hints.fact(item.fact).is_some() => reachable.push(item),
            Ok(Some(_)) => search.untranslatable([index], "fact_not_offered"),
            Ok(None) => {}
            Err(reason) => search.untranslatable([index], reason),
        }
    }
    reachable
}

#[cfg(test)]
pub(super) fn propose(
    source: &str,
    doc: &Document,
    slot: &Slot,
    goal: &Obligation,
    events: &[String],
    order: &Order,
    allowed: &Allowed,
) -> Search {
    let mut q = super::query::Query::default();
    q.order.clone_from(order);
    q.allowed.clone_from(allowed);
    from_query(source, doc, slot, goal, events, &q)
}

pub(super) fn from_query(
    source: &str,
    doc: &Document,
    slot: &Slot,
    goal: &Obligation,
    events: &[String],
    q: &super::query::Query,
) -> Search {
    let order = &q.order;
    let allowed = &q.allowed;
    let mut search = Search::default();
    let mut hints = Candidates::new(
        goal,
        doc,
        slot,
        allowed,
        existing_uses(doc, goal).unwrap_or_default(),
    );
    hints
        .lines
        .extend(q.plan.calls.iter().map(|call| Candidate {
            fact: call.name.clone(),
            line: call.line.clone(),
            prerequisites: call.prerequisites.clone(),
            events: vec![],
        }));
    let trace = reachable(events, &hints, &mut search);
    hints.skolems(
        ordered(&trace, Kind::Skolem, order, &mut search),
        &mut search,
    );
    hints.substitutions(ordered(&trace, Kind::Der, order, &mut search), &mut search);
    partial::requested(&mut hints, &trace, &mut search);
    hints.ground_facts(&mut search);
    if let Some(retained) = minimize(source, slot, std::mem::take(&mut hints.lines), &mut search) {
        let kept = retained
            .iter()
            .map(|item| item.fact.as_str())
            .collect::<BTreeSet<_>>();
        search.unused_allows = Some(unused_allows(slot, allowed, &kept, &q.plan.targets));
        let aliases = hints.aliases(&retained);
        let lines = retained
            .into_iter()
            .flat_map(|item| item.prerequisites.into_iter().chain([item.line]))
            .collect();
        search.proposal = Some(Proposal { lines, aliases });
    }
    search.unused_events.sort_by_key(|event| event.index);
    search
        .untranslatable_events
        .sort_by_key(|event| event.index);
    search
}

fn unused_allows(
    slot: &Slot,
    allowed: &Allowed,
    kept: &BTreeSet<&str>,
    recursive: &BTreeSet<String>,
) -> Vec<(Pos, String)> {
    slot.allows
        .iter()
        .filter(|(_, name)| {
            if recursive.contains(name) {
                return !kept.contains(name.as_str());
            }
            allowed
                .get(name)
                .is_none_or(|ids| !ids.iter().any(|id| kept.contains(id.as_str())))
        })
        .cloned()
        .collect()
}

// Remove instances before their binders. A trial with an out-of-scope
// witness fails replay, so it cannot justify deleting its introduction.
fn minimize(
    source: &str,
    slot: &Slot,
    lines: Vec<Candidate>,
    search: &mut Search,
) -> Option<Vec<Candidate>> {
    let mut lines = if replay(source, slot, &lines) == Some(true) {
        lines
    } else {
        recover(source, slot, lines, search)?
    };
    for i in (0..lines.len()).rev() {
        let removed = lines.remove(i);
        if replay(source, slot, &lines) == Some(true) {
            search.unused(removed.events, "unneeded_for_replay");
        } else {
            lines.insert(i, removed);
        }
    }
    Some(lines)
}

fn recover(
    source: &str,
    slot: &Slot,
    lines: Vec<Candidate>,
    search: &mut Search,
) -> Option<Vec<Candidate>> {
    let mut possible = Vec::new();
    let mut remaining = lines.into_iter();
    for line in remaining.by_ref() {
        possible.push(line);
        match replay(source, slot, &possible) {
            Some(true) => {
                for skipped in remaining {
                    search.unused(skipped.events, "unneeded_for_replay");
                }
                return Some(possible);
            }
            Some(false) => {}
            None => {
                let rejected = possible.pop().expect("the candidate was just inserted");
                search.untranslatable(rejected.events, "use_rejected");
            }
        }
    }
    if possible.is_empty() && complete_without_search(source, slot) {
        return Some(possible);
    }
    for item in possible {
        search.unused(item.events, "no_checked_proposal");
    }
    None
}
