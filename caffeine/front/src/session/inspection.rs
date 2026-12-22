//! Walk each arm against its current, independently replayed prefix.
use super::progress::{self, Progress};
use super::suggestions::{Edit, suggest_case};
use super::{CloseCase, Document, Solver, check, close_cases, forward, parse, query, recursive};
use serde_json::{Value, json};
use std::collections::VecDeque;

enum ArmResult {
    Done(bool),
    Branches(Vec<CloseCase>),
}

pub(super) struct Inspection<'a> {
    submitted: &'a Document,
    working: String,
    dependencies: Vec<String>,
    pages: Vec<Value>,
    previews: Vec<(usize, Vec<String>)>,
    limit: u32,
    suggest: bool,
}

impl<'a> Inspection<'a> {
    pub(super) fn new(submitted: &'a Document, source: &str, limit: u32, suggest: bool) -> Self {
        Self {
            submitted,
            working: source.to_owned(),
            dependencies: vec![],
            pages: vec![],
            previews: vec![],
            limit,
            suggest,
        }
    }

    pub(super) fn visit(
        &mut self,
        selected: Option<&str>,
        summary: &str,
        solver: &mut Solver<'_>,
    ) -> Result<(), String> {
        let proofs = crate::termination::proofs(self.submitted);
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

    fn theorem(
        &mut self,
        name: &str,
        has_more: bool,
        solver: &mut Solver<'_>,
    ) -> Result<bool, String> {
        let mut doc = parse(&self.working)?;
        let cases = close_cases(&doc.decls, name)
            .map_err(|e| crate::diagnostic("input", &self.working, e))?;
        let start = self.previews.len();
        let mut pending: VecDeque<_> = cases.into_iter().map(|case| (case, start)).collect();
        let mut unblocked = true;
        let mut shared_edit = false;
        while let Some((mut case, revision)) = pending.pop_front() {
            if self.previews.len() != revision {
                // Reparse before considering a sibling so its offsets and
                // validated use positions still refer to one source revision.
                case = find_arm(&doc, &case)?;
            }
            match self.arm(&mut doc, case, has_more, solver, shared_edit) {
                ArmResult::Done(complete) => unblocked &= complete,
                ArmResult::Branches(arms) => {
                    shared_edit = true;
                    pending.extend(arms.into_iter().map(|arm| (arm, self.previews.len())));
                }
            }
        }
        if self.previews.len() > start {
            self.dependencies.push(name.to_owned());
        }
        Ok(unblocked)
    }

    fn arm(
        &mut self,
        doc: &mut Document,
        mut case: CloseCase,
        has_more: bool,
        solver: &mut Solver<'_>,
        mut contingent: bool,
    ) -> ArmResult {
        loop {
            let plan = recursive::plan(&self.working, doc, &case.goal, case.needs_search);
            let q = forward::offers(doc, &mut case.goal, &plan.targets)
                .and_then(|()| query::prepare(doc, &case.goal, self.limit, plan))
                .unwrap_or_else(query::Query::unavailable);
            let mut page = initial(&case, &q, self.submitted, &self.dependencies, contingent);
            if !case.needs_search || !self.suggest {
                if case.needs_search && has_more {
                    page["notes"] = json!(["Later queries pending until this spec checks."]);
                }
                self.pages.push(page);
                return ArmResult::Done(!case.needs_search);
            }
            let result = suggest_case(&self.working, doc, &case, &q, &mut page, solver)
                .and_then(|edit| self.advance(doc, &case, edit));
            match result {
                Ok((Progress::SameArm(index), mut cases)) => {
                    self.pages.push(page);
                    let next = cases.swap_remove(index);
                    if !next.needs_search {
                        return ArmResult::Done(true);
                    }
                    case = next;
                    contingent = true;
                }
                Ok((Progress::Branches, cases)) => {
                    self.pages.push(page);
                    return ArmResult::Branches(cases);
                }
                Ok((Progress::Pending, _)) => unreachable!("advance requires a discharged goal"),
                Err(error) => {
                    page["lines"] = json!([]);
                    page["notes"] = json!([error]);
                    self.pages.push(page);
                    return ArmResult::Done(false);
                }
            }
        }
    }

    fn advance(
        &mut self,
        doc: &mut Document,
        case: &CloseCase,
        edit: Edit,
    ) -> Result<(Progress, Vec<CloseCase>), String> {
        if edit.source == self.working {
            return Err("The proposed working did not change this proof.".into());
        }
        let proposed = parse(&edit.source)?;
        let cases =
            close_cases(&proposed.decls, &case.goal.theorem).map_err(|error| error.message)?;
        let progress = progress::after(
            &proposed,
            &case.goal.theorem,
            &cases,
            case.goal.case.as_deref(),
            case.goal.check,
        )
        .ok_or("Missing proof arm")?;
        let next = match progress {
            Progress::SameArm(index) => &cases[index],
            // Each arm retains the effects of the shared prefix.
            Progress::Branches => &cases[0],
            Progress::Pending => {
                return Err("The proposed working did not discharge this goal.".into());
            }
        };
        let count = edit.steps + usize::from(case.goal.check.is_some());
        let effects = next
            .effects
            .iter()
            .skip(case.effects.len())
            .take(count)
            .cloned()
            .collect();
        self.previews.push((self.pages.len(), effects));
        self.working = edit.source;
        *doc = proposed;
        Ok((progress, cases))
    }

    pub(super) fn finish(
        mut self,
        source: &str,
        selected: Option<&str>,
    ) -> Result<(Vec<Value>, Option<String>), String> {
        let mut proposal = None;
        if self.working != source && check(&parse(&self.working)?.decls, selected).is_ok() {
            for (index, effects) in self.previews {
                self.pages[index]["preview_effects"] = json!(effects);
            }
            proposal = Some(self.working);
        }
        Ok((self.pages, proposal))
    }
}

fn find_arm(doc: &Document, prior: &CloseCase) -> Result<CloseCase, String> {
    close_cases(&doc.decls, &prior.goal.theorem)
        .map_err(|error| error.message)?
        .into_iter()
        .find(|case| case.goal.case == prior.goal.case)
        .ok_or_else(|| "Missing proof arm".into())
}

fn initial(
    case: &CloseCase,
    q: &query::Query,
    doc: &Document,
    dependencies: &[String],
    contingent: bool,
) -> Value {
    let g = &case.goal;
    let range = doc
        .slots
        .iter()
        .find(|slot| slot.matches(g))
        .map(|slot| json!({"start":slot.body_start,"end":slot.body_end}));
    let dependencies: Vec<_> = dependencies
        .iter()
        .map(String::as_str)
        .chain(contingent.then_some(g.theorem.as_str()))
        .collect();
    let diagnostic = if contingent {
        ""
    } else {
        case.open.as_deref().unwrap_or_default()
    };
    json!({
        "theorem":g.theorem, "name":g.case.as_deref().unwrap_or("Direct"), "check_index":g.check,
        "checked":case.open.is_none() && dependencies.is_empty(),
        "diagnostic":diagnostic,
        "dependencies":dependencies,"source_range":range,
        "effects":case.effects,"omitted":case.omitted,"observations":[], "notes":[],
        "declaration_origins":q.declaration_origins, "unused_allows":null,
        "untranslatable_events":[], "unused_events":[], "aliases":q.aliases,"query":q.display,"origins":q.origins,
        "input":g.original,"steps":case.steps,"solver":"", "solver_result":null,
        "events":[], "event_kinds":[], "typed_events":[], "arithmetic_origin":null,
        "snapshots":[], "smt":q.script,"lines":[], "warnings":q.warnings
    })
}
