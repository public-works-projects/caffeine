use super::{CloseCase, Document, Solver, arithmetic, hints, observe, query};
use crate::parser::{self, Slot};
use serde_json::{Value, json};
pub(super) fn suggest_case(
    source: &str,
    doc: &Document,
    case: &CloseCase,
    q: &query::Query,
    page: &mut Value,
    solver: &mut Solver<'_>,
) -> Result<String, String> {
    let goal = &case.goal;
    let slot = doc
        .slots
        .iter()
        .find(|s| s.theorem == goal.theorem && s.case == goal.case)
        .ok_or("Missing source span for this case")?;
    if doc.snapshot.is_some() {
        if q.script.is_empty() {
            return Err("Snapshot query unavailable".into());
        }
        observe(q, page, solver)?;
        return Err(
            "Inspecting a captured state. Add proof lines to check it as a theorem.".into(),
        );
    }
    if !slot.complete && hints::complete_without_search(source, slot) {
        return Ok(edit(source, slot, &[], page));
    }
    if q.script.is_empty() {
        return Err("Query unavailable".into());
    }
    let obs = observe(q, page, solver)?;
    let mut search = hints::propose(source, doc, slot, goal, &obs.events, &q.order, &q.allowed);
    arithmetic_working(source, slot, goal, q, &obs.events, page, &mut search);
    page["unused_allows"] = json!(search.unused_allows.map(|rows| {
        rows.into_iter()
            .map(|(pos, name)| json!({"line":pos.line,"name":name}))
            .collect::<Vec<_>>()
    }));
    for (key, rows) in [
        ("unused_events", search.unused_events),
        ("untranslatable_events", search.untranslatable_events),
    ] {
        page[key] = json!(
            rows.into_iter()
                .map(|e| json!({"index":e.index,"reason":e.reason}))
                .collect::<Vec<_>>()
        );
    }
    let lines = search.proposal.ok_or(
        "The observed instances are insufficient for independent replay. The theorem remains open.",
    )?;
    page["aliases"] = json!(q.aliases.iter().chain(&lines.aliases).collect::<Vec<_>>());
    Ok(edit(source, slot, &lines.lines, page))
}

fn edit(source: &str, slot: &Slot, lines: &[String], page: &mut Value) -> String {
    let mut shown = lines.to_vec();
    if !slot.complete {
        shown.push("close".into());
    }
    page["lines"] = json!(shown);
    parser::insert(source, slot, lines)
}

fn arithmetic_working(
    source: &str,
    slot: &Slot,
    goal: &caffeine_kernel::Obligation,
    q: &query::Query,
    events: &[String],
    page: &mut Value,
    search: &mut hints::Search,
) {
    let mut used = None;
    let tried = search.proposal.is_none();
    if tried
        && let Some((lines, index)) = arithmetic::suggest(goal, events, &q.origins, |lines| {
            hints::replay_lines(source, slot, lines) == Some(true)
        })
    {
        used = index;
        page["arithmetic_origin"] = match index {
            Some(event) => json!({"kind":"solver","event":event}),
            None => json!({"kind":"source"}),
        };
        search.proposal = Some(hints::Proposal {
            lines,
            aliases: vec![],
        });
    }
    for (index, raw) in events.iter().enumerate() {
        if !raw.starts_with("arithmetic ") || used == Some(index) {
            continue;
        }
        if tried && used.is_none() {
            search.untranslatable_events.push(hints::EventDrop {
                index,
                reason: "no_replayed_arithmetic_step",
            });
        } else {
            search.unused_events.push(hints::EventDrop {
                index,
                reason: "unneeded_for_replay",
            });
        }
    }
    search.unused_events.sort_by_key(|row| row.index);
    search.untranslatable_events.sort_by_key(|row| row.index);
}
