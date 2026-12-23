use super::{CloseCase, Document, Solver, arithmetic, hints, observe, query};
use crate::parser::{self, Slot};
use crate::trace::Trace;
use serde_json::{Value, json};

pub(super) struct Edit {
    pub(super) source: String,
    pub(super) steps: usize,
}

pub(super) fn suggest_case(
    source: &str,
    doc: &Document,
    case: &CloseCase,
    q: &query::Query,
    page: &mut Value,
    solver: &mut Solver<'_>,
    trace: &Trace,
) -> Result<Edit, String> {
    let goal = &case.goal;
    let slot = doc
        .slots
        .iter()
        .find(|slot| slot.matches(goal))
        .ok_or("Missing source span for this case")?;
    if doc.snapshot.is_some() {
        if q.script.is_empty() {
            return Err("Snapshot query unavailable".into());
        }
        observe(q, page, solver, trace)?;
        return Err(
            "This solver snapshot is for inspection. Edit the proof in the original source.".into(),
        );
    }
    if !slot.complete {
        let step = trace.start("bare_close", json!({}));
        let done = hints::complete_without_search(source, slot);
        step.finish(if done { "accepted" } else { "open" }, Value::Null);
        if done {
            return Ok(edit(source, slot, &[], page));
        }
    }
    if q.script.is_empty() {
        return Err("Query unavailable".into());
    }
    let obs = observe(q, page, solver, trace)?;
    if let (Some(parsed), Some(events)) =
        (obs.assertions.first(), page["typed_events"].as_array_mut())
    {
        arithmetic::link_assertions(goal, parsed, q.origins.len(), events);
    }
    let step = trace.start("reconstruction", json!({"events":obs.events.len()}));
    let mut search = hints::from_query(source, doc, slot, goal, &obs.events, q, trace);
    arithmetic_working(goal, &q.origins, &obs, page, &mut search, trace, |lines| {
        hints::replay_lines(source, slot, lines) == Some(true)
    });
    if search.proposal.is_none() {
        search.proposal = super::recursive::with_arithmetic(source, slot, goal, &q.plan, trace);
    }
    dispositions(page, &mut search);
    if let Some(proposal) = search.proposal {
        page["aliases"] = json!(
            q.aliases
                .iter()
                .chain(&proposal.aliases)
                .collect::<Vec<_>>()
        );
        let result = edit(source, slot, &proposal.lines, page);
        step.finish("accepted", json!({"form":"linear"}));
        return Ok(result);
    }
    if q.plan.numeric
        && let Some((updated, lines)) = super::recursive::split(source, doc, slot, goal, trace)
    {
        show_working(slot, &lines, page);
        step.finish("accepted", json!({"form":"conditional"}));
        return Ok(Edit {
            source: updated,
            steps: 0,
        });
    }
    step.finish("open", Value::Null);
    Err(
        "The observed instances are insufficient for independent replay. The theorem remains open."
            .into(),
    )
}

fn dispositions(page: &mut Value, search: &mut hints::Search) {
    page["unused_allows"] = json!(search.unused_allows.take().map(|rows| {
        rows.into_iter()
            .map(|(pos, name)| json!({"line":pos.line,"name":name}))
            .collect::<Vec<_>>()
    }));
    for (key, rows) in [
        ("unused_events", std::mem::take(&mut search.unused_events)),
        (
            "untranslatable_events",
            std::mem::take(&mut search.untranslatable_events),
        ),
    ] {
        page[key] = json!(rows.into_iter().map(event_note).collect::<Vec<_>>());
    }
}

fn edit(source: &str, slot: &Slot, lines: &[String], page: &mut Value) -> Edit {
    show_working(slot, lines, page);
    Edit {
        source: parser::insert(source, slot, lines),
        steps: lines.len(),
    }
}

fn show_working(slot: &Slot, lines: &[String], page: &mut Value) {
    if lines
        .iter()
        .any(|line| line.trim_start().starts_with("arith "))
        && page["arithmetic_origin"].is_null()
    {
        page["arithmetic_origin"] = json!({"kind":"source"});
    }
    let mut shown = lines.to_vec();
    if !slot.complete {
        shown.push("close".into());
    }
    page["lines"] = json!(shown);
}

fn arithmetic_working(
    goal: &caffeine_kernel::Obligation,
    origins: &[String],
    observation: &super::Observation,
    page: &mut Value,
    search: &mut hints::Search,
    trace: &Trace,
    mut accept: impl FnMut(&[String]) -> bool,
) {
    let events = &observation.events;
    let mut used = None;
    let tried = search.proposal.is_none();
    let proposed = tried
        .then(|| {
            let step = trace.start("arithmetic", json!({"events":events.len()}));
            let answer = arithmetic::suggest(
                goal,
                events,
                origins,
                observation.assertions.first().map(String::as_str),
                |lines| {
                    let test = trace.start("arithmetic_replay", json!({"lines":lines}));
                    let ok = accept(lines);
                    test.finish(if ok { "accepted" } else { "rejected" }, Value::Null);
                    ok
                },
            );
            step.finish(
                if answer.is_some() { "accepted" } else { "open" },
                json!({"event":answer.as_ref().and_then(|(_, i)| *i)}),
            );
            answer
        })
        .flatten();
    if let Some((lines, index)) = proposed {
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

// Preserve the stable code and original trace index for editors and tests.
fn event_note(event: hints::EventDrop) -> Value {
    let message = match event.reason {
        "partial_instantiation" => "Z3 supplied only some of the arguments this fact needs.",
        "unlinked_solver_term" => "A solver term has no confirmed match in this proof.",
        "untranslatable_arguments" => {
            "These arguments cannot be written using names in scope here."
        }
        "unsupported_specialization" => {
            "The supplied arguments do not match a supported use of this fact."
        }
        "typed_event_limit" => "The sort records exceeded the search budget.",
        "explicit_sort_arguments_required" => "This fact needs explicit sort arguments.",
        "specialization_without_supported_request" => {
            "No supported request used this sort specialization."
        }
        "missing_specialization" => "No earlier sort specialization matches this request.",
        "ambiguous_specialization" => "Several sort specializations match this request.",
        "unsupported_sort_substitution" => "The recorded sorts cannot be used in this scope.",
        "specialization_shape_changed" => "The specialized formula changed beyond its sorts.",
        "sort_application_not_yet_supported" => {
            "Caffeine cannot yet turn this sort specialization into a proof line."
        }
        "fact_not_offered" => "The referenced fact was unavailable for this query.",
        "binder_order_unavailable" => {
            "The query does not identify the order of this fact’s parameters."
        }
        "ambiguous_bindings" => "Z3 supplied conflicting values for the same parameter.",
        "incomplete_bindings" => {
            "The recorded values do not cover exactly the parameters of this fact."
        }
        "ambiguous_witness" => {
            "The solver’s witness cannot be matched to a unique name in this proof."
        }
        "witness_instance_unavailable" => "This use cannot introduce the witnesses shown by Z3.",
        "invalid_event" => "The worker returned an event that Caffeine could not read.",
        "no_replayed_arithmetic_step" => "This event did not yield a checked arithmetic step.",
        "use_rejected" => "Caffeine could not replay the proposed use in this proof.",
        "already_submitted" => "This use is already present in the submitted proof.",
        "duplicate" => "This event repeats a binding or use already considered.",
        "unneeded_for_replay" => "This case replayed without this event.",
        "no_checked_proposal" => "The proposed uses did not produce a checked proof.",
        "candidate_limit" => "The search reached its limit on proposed proof lines.",
        _ => "Caffeine could not use this event in the proposed proof.",
    };
    json!({"index":event.index,"reason":event.reason,"message":message})
}
