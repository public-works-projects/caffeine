//! Local replay is authoritative. Solver data and proposed edits are disposable.
mod automatic;
mod encode;
mod hints;
mod pattern;
mod query;
mod stages;
#[cfg(test)]
mod tests;

use caffeine_discovery::{Observation, snapshot, solve_close};
use caffeine_front::v1::{self, Document, Slot};
use caffeine_kernel::{CloseCase, check, close_cases, syntax::DeclKind};
use serde_json::{Value, json};

pub use stages::{Stage, search};

fn parse(source: &str) -> Result<Document, String> {
    v1::parse(source).map_err(|e| super::diagnostic("input", source, e))
}

pub fn run(source: &str, suggest: bool) -> Result<Value, String> {
    evaluate(source, None, suggest, 1_000_000)
}

fn snapshot_view(raw: &str, declarations: &str, name: &str) -> Result<Value, String> {
    let mut view = json!({"name":name,"raw":raw});
    for (key, compact) in [("ordered", false), ("compact", true)] {
        snapshot::verify(raw, declarations, compact)?;
        let text = snapshot::render(raw, declarations, compact)?;
        let parsed = parse(&text)?;
        let theorem = parsed.decls.last().ok_or("No snapshot theorem")?;
        close_cases(&parsed.decls, &theorem.name).map_err(|e| e.message)?;
        view[key] = json!(text);
    }
    Ok(view)
}

fn observe(q: &query::Query, page: &mut Value) -> Result<Observation, String> {
    let obs = solve_close(q.script.clone())?;
    let outcome = match obs.output.lines().next() {
        Some("unsat") => "Z3 found a contradiction",
        Some("sat") => "Z3 found a model",
        Some("unknown") => "Z3 gave up",
        _ => return Err("Unexpected response from the worker".into()),
    };
    page["solver"] = json!(outcome);
    page["statistics"] = json!(obs.output);
    page["events"] = json!(obs.events);
    let stages = ["Parsed", "Asserted", "Returned"];
    if obs.assertions.len() != stages.len() {
        return Err(format!(
            "Incomplete worker capture: expected three snapshots, received {}",
            obs.assertions.len()
        ));
    }
    let snapshots = obs
        .assertions
        .iter()
        .zip(stages)
        .map(|(raw, name)| {
            snapshot_view(raw, &q.declarations, name).unwrap_or_else(|e| {
                let note = format!("Snapshot unavailable: {e}");
                json!({"name":name,"error":e,"raw":raw,"ordered":note,"compact":note})
            })
        })
        .collect::<Vec<_>>();
    page["snapshots"] = json!(snapshots);
    Ok(obs)
}

fn initial(case: &CloseCase, q: &query::Query) -> Value {
    let g = &case.goal;
    let mut details = case.open.iter().cloned().collect::<Vec<_>>();
    details.extend(q.warnings.clone());
    json!({
        "theorem":g.theorem, "name":g.case.as_deref().unwrap_or("Direct"),
        "checked":case.open.is_none(), "diagnostic":details.join("\n"),
        "input":g.original,"steps":case.steps,"solver":"", "events":[],
        "snapshots":[],"smt":q.script,"lines":[], "warnings":q.warnings
    })
}

fn suggest_case(
    source: &str,
    doc: &Document,
    case: &CloseCase,
    q: &query::Query,
    page: &mut Value,
) -> Result<String, String> {
    let goal = &case.goal;
    let slot = doc
        .slots
        .iter()
        .find(|s| s.theorem == goal.theorem && s.case == goal.case)
        .ok_or("Missing source span for this case")?;
    if !slot.complete
        && let Some(lines) = hints::propose(source, doc, slot, goal, &[], &q.order)
    {
        return Ok(edit(source, slot, &lines, page));
    }
    if q.script.is_empty() {
        return Err("Query unavailable".into());
    }
    let obs = observe(q, page)?;
    let lines = hints::propose(source, doc, slot, goal, &obs.events, &q.order).ok_or(
        "The observed instances are insufficient for independent replay. The theorem remains open.",
    )?;
    Ok(edit(source, slot, &lines, page))
}

fn edit(source: &str, slot: &Slot, lines: &[String], page: &mut Value) -> String {
    let mut shown = lines.to_vec();
    if !slot.complete {
        shown.push("close".into());
    }
    page["lines"] = json!(shown);
    v1::insert(source, slot, lines)
}

fn note(page: &mut Value, text: &str) {
    let was = page["diagnostic"].as_str().unwrap_or_default();
    page["diagnostic"] = json!(format!("{was}\n{text}"));
}

fn evaluate(
    source: &str,
    selected: Option<&str>,
    suggest: bool,
    limit: u32,
) -> Result<Value, String> {
    let doc = parse(source)?;
    let status = check(&doc.decls, selected);
    let summary = match &status {
        Ok(reports) => format!("Checked independently · {} theorem(s)", reports.len()),
        Err(e) => e.message.clone(),
    };
    let mut pages = Vec::new();
    let mut working = source.to_owned();
    let mut found = selected.is_none();
    let theorems = doc
        .decls
        .iter()
        .filter(|d| matches!(d.kind, DeclKind::Theorem { .. }));
    let last = theorems.clone().next_back().map(|d| &d.name);
    for d in theorems {
        let current = parse(&working)?;
        let cases = close_cases(&current.decls, &d.name)
            .map_err(|e| super::diagnostic("input", &working, e))?;
        let prefix_changed = working != source;
        let mut blocked = false;
        for case in cases {
            let q =
                query::lower(&current, &case.goal, limit).unwrap_or_else(query::Query::unavailable);
            let mut page = initial(&case, &q);
            if prefix_changed {
                page["checked"] = json!(false);
                note(
                    &mut page,
                    "This preview assumes the proposed edits to earlier theorems.",
                );
            }
            if case.open.is_some() {
                if suggest {
                    match suggest_case(&working, &parse(&working)?, &case, &q, &mut page) {
                        Ok(edit) => working = edit,
                        Err(e) => {
                            note(&mut page, &e);
                            blocked = true;
                        }
                    }
                } else {
                    if Some(&d.name) != last {
                        note(
                            &mut page,
                            "Later queries pending until this theorem checks.",
                        );
                    }
                    blocked = true;
                }
            }
            pages.push(page);
        }
        if selected == Some(&d.name) {
            found = true;
            break;
        }
        if blocked {
            break;
        }
    }
    if !found && let Some(name) = selected {
        return Err(format!("Cannot reach theorem '{name}': {summary}"));
    }
    let proposal = if working != source && check(&parse(&working)?.decls, selected).is_ok() {
        Some(working)
    } else {
        None
    };
    Ok(json!({"checked":status.is_ok(),"summary":summary,"cases":pages,"proposal":proposal}))
}
