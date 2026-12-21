//! Local replay is authoritative. Solver data and proposed edits are disposable.
mod automatic;
mod captures;
mod encode;
mod hints;
mod observations;
mod pattern;
mod query;
mod stages;
#[cfg(test)]
mod tests;

use caffeine_discovery::{Observation, solve_close};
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
    page["observations"] = json!(observations::render(&obs.events));
    page["snapshots"] = json!(captures::snapshots(&obs.assertions, &q.origins)?);
    Ok(obs)
}

fn initial(case: &CloseCase, q: &query::Query, doc: &Document, dependencies: &[String]) -> Value {
    let g = &case.goal;
    let range = doc
        .slots
        .iter()
        .find(|slot| slot.theorem == g.theorem && slot.case == g.case)
        .map(|slot| json!({"start":slot.body_start,"end":slot.body_end}));
    json!({
        "theorem":g.theorem, "name":g.case.as_deref().unwrap_or("Direct"),
        "checked":case.open.is_none() && dependencies.is_empty(),
        "diagnostic":case.open.as_deref().unwrap_or_default(),
        "dependencies":dependencies,"source_range":range,
        "effects":case.effects,"omitted":case.omitted,"observations":[],
        "aliases":q.aliases,"query":q.display,"origins":q.origins,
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
    if doc.snapshot.is_some() {
        if q.script.is_empty() {
            return Err("Snapshot query unavailable".into());
        }
        observe(q, page)?;
        return Err(
            "Inspecting a captured state. Add proof lines to check it as a theorem.".into(),
        );
    }
    if !slot.complete
        && let Some(lines) = hints::propose(source, doc, slot, goal, &[], &q.order)
    {
        return Ok(edit(source, slot, &lines.lines, page));
    }
    if q.script.is_empty() {
        return Err("Query unavailable".into());
    }
    let obs = observe(q, page)?;
    let lines = hints::propose(source, doc, slot, goal, &obs.events, &q.order).ok_or(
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
    v1::insert(source, slot, lines)
}

fn note(page: &mut Value, text: &str) {
    let was = page["diagnostic"].as_str().unwrap_or_default();
    page["diagnostic"] = json!(format!("{was}\n{text}").trim());
}

// The edit helper appends uses immediately before close. Only display
// consequences from the rechecked proposal, skipping existing use lines.
fn preview_effects(pages: &mut [Value], doc: &Document) -> Result<(), String> {
    for page in pages {
        if page["lines"].as_array().is_none_or(Vec::is_empty) {
            continue;
        }
        let theorem = page["theorem"].as_str().ok_or("Missing theorem")?;
        let cases = close_cases(&doc.decls, theorem).map_err(|e| e.message)?;
        let case = cases
            .into_iter()
            .find(|c| page["name"] == c.goal.case.as_deref().unwrap_or("Direct"))
            .ok_or("Missing preview case")?;
        let skip = page["effects"].as_array().map_or(0, Vec::len);
        page["preview_effects"] = json!(case.effects.get(skip..).ok_or("Missing preview effects")?);
    }
    Ok(())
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
    let mut dependencies = Vec::new();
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
        let mut edited = false;
        let mut blocked = false;
        for case in cases {
            let q =
                query::lower(&current, &case.goal, limit).unwrap_or_else(query::Query::unavailable);
            let mut page = initial(&case, &q, &doc, &dependencies);
            if case.open.is_some() {
                if suggest {
                    match suggest_case(&working, &parse(&working)?, &case, &q, &mut page) {
                        Ok(edit) => {
                            edited = true;
                            working = edit;
                        }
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
        if edited {
            dependencies.push(d.name.clone());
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
    let mut proposal = None;
    if working != source {
        let proposed = parse(&working)?;
        if check(&proposed.decls, selected).is_ok() {
            preview_effects(&mut pages, &proposed)?;
            proposal = Some(working);
        }
    }
    Ok(json!({"checked":status.is_ok(),"summary":summary,"cases":pages,"proposal":proposal}))
}
