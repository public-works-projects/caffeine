//! Record source candidates once, then reference them by index during replay.
use super::{BTreeSet, Candidate, Search, Slot, Trace, replay_lines};
use serde_json::{Value, json};

pub(super) fn minimize(
    source: &str,
    slot: &Slot,
    candidates: Vec<Candidate>,
    search: &mut Search,
    trace: &Trace,
) -> Option<Vec<Candidate>> {
    let step = trace.start(
        "hint_candidates",
        json!({"candidates": catalog(&candidates)}),
    );
    let trials = Trials {
        source,
        slot,
        trace,
        candidates: &candidates,
    };
    let retained = trials.select(search);
    let kept = retained.as_deref().unwrap_or_default();
    let dropped: Vec<_> = (0..candidates.len())
        .filter(|i| !kept.contains(i))
        .collect();
    let retained_events: BTreeSet<_> = kept
        .iter()
        .flat_map(|&id| {
            candidates[id]
                .events
                .iter()
                .chain(&candidates[id].inferred_events)
        })
        .collect();
    step.finish(
        if retained.is_some() {
            "accepted"
        } else {
            "open"
        },
        json!({"retained": kept, "dropped": dropped, "retained_event_indices": retained_events}),
    );
    let kept = retained?;
    Some(
        candidates
            .into_iter()
            .enumerate()
            .filter_map(|(i, candidate)| kept.contains(&i).then_some(candidate))
            .collect(),
    )
}

fn catalog(candidates: &[Candidate]) -> Vec<Value> {
    candidates
        .iter()
        .enumerate()
        .map(|(id, item)| {
            let lines: Vec<_> = item.prerequisites.iter().chain([&item.line]).collect();
            json!({
                "id": id, "fact": item.fact, "lines": lines, "source": item.source,
                "event_indices": item.events, "inferred_event_indices": item.inferred_events,
            })
        })
        .collect()
}

struct Trials<'a> {
    source: &'a str,
    slot: &'a Slot,
    trace: &'a Trace,
    candidates: &'a [Candidate],
}

impl Trials<'_> {
    fn replay(&self, ids: &[usize], phase: &str, candidate: Option<usize>) -> Option<bool> {
        let step = self.trace.start(
            "hint_replay",
            json!({
                "phase": phase, "candidates": ids, "candidate": candidate,
            }),
        );
        let lines: Vec<_> = ids
            .iter()
            .flat_map(|&id| {
                let item = &self.candidates[id];
                item.prerequisites.iter().chain([&item.line]).cloned()
            })
            .collect();
        step.cost(json!({"candidate_count": ids.len(), "line_count": lines.len()}));
        let result = replay_lines(self.source, self.slot, &lines);
        let outcome = match result {
            Some(true) => "accepted",
            Some(false) => "open",
            None => "rejected",
        };
        step.finish(outcome, json!({}));
        result
    }

    fn select(&self, search: &mut Search) -> Option<Vec<usize>> {
        let all: Vec<_> = (0..self.candidates.len()).collect();
        let mut ids = if self.replay(&all, "initial", None) == Some(true) {
            all
        } else {
            self.recover(search)?
        };
        // Remove instances before their binders. A trial with an out-of-scope
        // witness fails replay, so it cannot justify deleting its introduction.
        for i in (0..ids.len()).rev() {
            let removed = ids.remove(i);
            if self.replay(&ids, "minimize", Some(removed)) == Some(true) {
                search.unused(self.events(removed), "unneeded_for_replay");
            } else {
                ids.insert(i, removed);
            }
        }
        Some(ids)
    }

    fn recover(&self, search: &mut Search) -> Option<Vec<usize>> {
        let mut possible = Vec::new();
        let mut remaining = 0..self.candidates.len();
        for id in remaining.by_ref() {
            possible.push(id);
            match self.replay(&possible, "recovery", Some(id)) {
                Some(true) => {
                    for skipped in remaining {
                        search.unused(self.events(skipped), "unneeded_for_replay");
                    }
                    return Some(possible);
                }
                Some(false) => {}
                None => {
                    let rejected = possible.pop().expect("the candidate was just inserted");
                    search.untranslatable(self.events(rejected), "use_rejected");
                }
            }
        }
        if possible.is_empty() && self.replay(&possible, "recovery_empty", None) == Some(true) {
            return Some(possible);
        }
        for id in possible {
            search.unused(self.events(id), "no_checked_proposal");
        }
        None
    }

    fn events(&self, id: usize) -> impl Iterator<Item = usize> + '_ {
        self.candidates[id].events.iter().copied()
    }
}
