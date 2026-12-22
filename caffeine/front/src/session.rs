//! Local replay is authoritative. Solver data and proposed edits are disposable.
mod automatic;
mod captures;
mod encode;
mod forward;
mod hints;
mod observations;
mod pattern;
mod query;
mod stages;
#[cfg(test)]
mod tests;

use crate::parser::{self, Document, Slot};
use caffeine_discovery::{Observation, solve_close};
use caffeine_kernel::{CloseCase, check, close_cases, syntax::DeclKind};
use serde_json::{Value, json};

pub use stages::{Options, Stage, search};

type Solver<'a> = dyn FnMut(String) -> Result<Observation, String> + 'a;

fn parse(source: &str) -> Result<Document, String> {
    parser::parse(source).map_err(|e| super::diagnostic("input", source, e))
}

pub fn run(source: &str, suggest: bool) -> Result<Value, String> {
    run_with_solver(source, suggest, solve_close)
}

/// Inspect source and optionally use one solver observation per unresolved case.
/// The callback receives the exact SMT query. Every proposed edit is checked
/// independently against the source before it is returned.
pub fn run_with_solver(
    source: &str,
    suggest: bool,
    mut solver: impl FnMut(String) -> Result<Observation, String>,
) -> Result<Value, String> {
    evaluate(source, None, suggest, 1_000_000, &mut solver)
}

fn observe(
    q: &query::Query,
    page: &mut Value,
    solver: &mut Solver<'_>,
) -> Result<Observation, String> {
    let obs = solver(q.script.clone())?;
    let mut lines = obs.output.lines();
    let answer = lines.next().unwrap_or_default();
    let verdict = match answer {
        "unsat" => "Z3 thinks the goal follows",
        "sat" => "Z3 thinks the goal can fail",
        "unknown" => "Z3 could not decide",
        _ => return Err("Unexpected response from the worker".into()),
    };
    let reason = if answer == "unknown" {
        lines
            .find_map(|line| line.strip_prefix(":reason-unknown "))
            .filter(|s| !s.is_empty())
    } else {
        None
    };
    page["solver"] = json!(verdict);
    page["solver_result"] = json!({"answer": answer, "reason_unknown": reason});
    page["statistics"] = json!(obs.output);
    describe(&obs, page, &q.origins)?;
    Ok(obs)
}

pub(crate) fn describe(
    obs: &Observation,
    page: &mut Value,
    origins: &[String],
) -> Result<(), String> {
    page["typed_events"] = Value::Array(observations::typed_events(&obs.events));
    let (kinds, descriptions) = observations::render(&obs.events);
    page["events"] = json!(obs.events);
    page["event_kinds"] = json!(kinds);
    page["observations"] = json!(descriptions);
    page["snapshots"] = json!(captures::snapshots(&obs.assertions, origins)?);
    Ok(())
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
        "effects":case.effects,"omitted":case.omitted,"observations":[], "notes":[],
        "declaration_origins":q.declaration_origins, "unused_allows":null,
        "untranslatable_events":[], "unused_events":[], "aliases":q.aliases,"query":q.display,"origins":q.origins,
        "input":g.original,"steps":case.steps,"solver":"", "solver_result":null,
        "events":[], "event_kinds":[], "typed_events":[],
        "snapshots":[],"smt":q.script,"lines":[], "warnings":q.warnings
    })
}

fn suggest_case(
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
    let search = hints::propose(source, doc, slot, goal, &obs.events, &q.order, &q.allowed);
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

struct Inspection<'a> {
    doc: &'a Document,
    working: String,
    dependencies: Vec<String>,
    pages: Vec<Value>,
    limit: u32,
    suggest: bool,
}

impl Inspection<'_> {
    // Pin ranges to the submitted document. Later theorems are evaluated
    // against the tentatively edited prefix and must retain that dependency.
    fn theorem(
        &mut self,
        name: &str,
        has_more: bool,
        solver: &mut Solver<'_>,
    ) -> Result<bool, String> {
        let current = parse(&self.working)?;
        let cases = close_cases(&current.decls, name)
            .map_err(|e| super::diagnostic("input", &self.working, e))?;
        let mut edited = false;
        let mut blocked = false;
        for mut case in cases {
            let q = forward::offers(&current, &mut case.goal)
                .and_then(|()| query::lower(&current, &case.goal, self.limit))
                .unwrap_or_else(query::Query::unavailable);
            let mut page = initial(&case, &q, self.doc, &self.dependencies);
            if case.needs_search {
                if self.suggest {
                    let source = &self.working;
                    match suggest_case(source, &parse(source)?, &case, &q, &mut page, solver) {
                        Ok(edit) => {
                            edited = true;
                            self.working = edit;
                        }
                        Err(e) => {
                            page["notes"] = json!([e]);
                            blocked = true;
                        }
                    }
                } else {
                    if has_more {
                        page["notes"] = json!(["Later queries pending until this theorem checks."]);
                    }
                    blocked = true;
                }
            }
            self.pages.push(page);
        }
        if edited {
            self.dependencies.push(name.to_owned());
        }
        Ok(!blocked)
    }
}

fn evaluate(
    source: &str,
    selected: Option<&str>,
    suggest: bool,
    limit: u32,
    solver: &mut Solver<'_>,
) -> Result<Value, String> {
    let doc = parse(source)?;
    let status = check(&doc.decls, selected);
    let summary = match &status {
        Ok(reports) => format!("Checked independently · {} theorem(s)", reports.len()),
        Err(e) => e.message.clone(),
    };
    let mut inspection = Inspection {
        doc: &doc,
        working: source.to_owned(),
        dependencies: vec![],
        pages: vec![],
        limit,
        suggest,
    };
    let mut found = selected.is_none();
    let theorems = doc
        .decls
        .iter()
        .filter(|d| matches!(&d.kind, DeclKind::Theorem {proof,..} if !matches!(proof.kind,caffeine_kernel::syntax::ProofKind::Todo)));
    let last = theorems.clone().next_back().map(|d| &d.name);
    for d in theorems {
        let can_continue = inspection.theorem(&d.name, Some(&d.name) != last, solver)?;
        if selected == Some(&d.name) {
            found = true;
            break;
        }
        if !can_continue {
            break;
        }
    }
    if !found && let Some(name) = selected {
        return Err(format!("Cannot reach theorem '{name}': {summary}"));
    }
    let Inspection {
        mut pages, working, ..
    } = inspection;
    let mut proposal = None;
    if working != source {
        let proposed = parse(&working)?;
        if check(&proposed.decls, selected).is_ok() {
            preview_effects(&mut pages, &proposed)?;
            proposal = Some(working);
        }
    }
    let mut result =
        json!({"checked":status.is_ok(),"summary":summary,"cases":pages,"proposal":proposal});
    crate::assumptions::attach(&doc, &mut result);
    Ok(result)
}
