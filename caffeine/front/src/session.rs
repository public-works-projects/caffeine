//! Local replay is authoritative. Solver data and proposed edits are disposable.
mod arithmetic;
mod suggestions;
use suggestions::suggest_case;
mod automatic;
mod captures;
mod encode;
mod forward;
mod hints;
mod observations;
mod pattern;
mod query;
mod recursive;
mod stages;
#[cfg(test)]
mod tests;

use crate::parser::{self, Document};
use caffeine_discovery::{Observation, solve_close};
use caffeine_kernel::{CloseCase, check, check_detailed, close_cases};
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
    record_result(&obs, page, Subject::Goal)?;
    describe(&obs, page, &q.origins)?;
    Ok(obs)
}

pub(crate) enum Subject {
    Goal,
    Inspection,
}

pub(crate) fn record_result(
    obs: &Observation,
    page: &mut Value,
    subject: Subject,
) -> Result<(), String> {
    let mut lines = obs.output.lines();
    let answer = lines.next().unwrap_or_default();
    let verdict = match (subject, answer) {
        (Subject::Goal, "unsat") => "Z3 thinks the goal follows",
        (Subject::Goal, "sat") => "Z3 thinks the goal can fail",
        (Subject::Inspection, "unsat") => "Z3 reports unsatisfiable assertions",
        (Subject::Inspection, "sat") => "Z3 reports satisfiable assertions",
        (_, "unknown") => "Z3 could not decide",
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
    Ok(())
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
        "events":[], "event_kinds":[], "typed_events":[],"arithmetic_origin":null,
        "snapshots":[],"smt":q.script,"lines":[], "warnings":q.warnings
    })
}

// Display consequences of the rechecked proposal only, skipping submitted proof lines.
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
    fn visit(
        &mut self,
        selected: Option<&str>,
        summary: &str,
        solver: &mut Solver<'_>,
    ) -> Result<(), String> {
        let proofs = crate::termination::proofs(self.doc);
        for (i, decl) in proofs.iter().enumerate() {
            let proceed = self.theorem(&decl.name, i + 1 < proofs.len(), solver)?;
            if selected == Some(&decl.name) {
                return Ok(());
            }
            if !proceed {
                break;
            }
        }
        if let Some(name) = selected {
            return Err(format!("Cannot reach theorem '{name}': {summary}"));
        }
        Ok(())
    }

    // Pin ranges to the submitted document. Later theorems are evaluated
    // against the tentatively edited prefix and must retain that dependency.
    fn theorem(
        &mut self,
        name: &str,
        has_more: bool,
        solver: &mut Solver<'_>,
    ) -> Result<bool, String> {
        // Trial insertions and exported instance positions share this revision.
        // Real edits below reparse the evolving source for each arm.
        let baseline = self.working.clone();
        let current = parse(&baseline)?;
        let cases = close_cases(&current.decls, name)
            .map_err(|e| super::diagnostic("input", &self.working, e))?;
        let mut edited = false;
        let mut blocked = false;
        for mut case in cases {
            let plan = recursive::plan(&baseline, &current, &case.goal, case.needs_search);
            let q = forward::offers(&current, &mut case.goal, &plan.targets)
                .and_then(|()| query::prepare(&current, &case.goal, self.limit, plan))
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
                        page["notes"] = json!(["Later queries pending until this spec checks."]);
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
    let status = check_detailed(&doc.decls, selected);
    let summary = match &status {
        Ok(reports) => format!(
            "{} independently",
            crate::diagnostics::checked_summary(reports.len())
        ),
        Err(e) => e.error().message.clone(),
    };
    let mut inspection = Inspection {
        doc: &doc,
        working: source.to_owned(),
        dependencies: vec![],
        pages: vec![],
        limit,
        suggest,
    };
    inspection.visit(selected, &summary, solver)?;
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
    let (state, diagnostic) = status
        .as_ref()
        .err()
        .map(crate::diagnostics::failure_fields)
        .unwrap_or(("checked", Value::Null));
    let mut result = json!({
        "checked":status.is_ok(),"status":state,"diagnostic":diagnostic,
        "summary":summary,"cases":pages,"proposal":proposal,
    });
    crate::assumptions::attach(&doc, &mut result);
    Ok(result)
}
