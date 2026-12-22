//! Walk each arm against its current, independently replayed prefix.
mod decrease;
mod page;
mod source;

use super::progress::{self, Progress};
use super::suggestions::{Edit, suggest_case};
use super::{CloseCase, Document, Solver, check, close_cases, forward, parse, query, recursive};
use crate::trace::Trace;
use serde_json::{Value, json};
use source::Insertion;
use std::collections::VecDeque;

enum ArmResult {
    Done(bool),
    Branches(Vec<CloseCase>),
}

enum EditTarget {
    Slot(usize),
    Decrease(usize),
}

impl EditTarget {
    fn progress(
        &self,
        prior: &CloseCase,
        doc: &Document,
        cases: &[CloseCase],
        updated: &str,
        insertion: Insertion,
    ) -> Result<Progress, String> {
        let at = match *self {
            Self::Slot(at) => at,
            Self::Decrease(at) => {
                let moved = decrease::position(updated, insertion.forward(at))
                    .ok_or("Missing recursive use after the proposed insertion")?;
                return Ok(decrease::after(prior, cases, moved));
            }
        };
        progress::after(
            doc,
            &prior.goal.theorem,
            cases,
            prior.goal.case.as_deref(),
            prior.goal.check,
            updated,
            at..insertion.forward(at),
        )
        .ok_or_else(|| "Missing proof arm".into())
    }
}

pub(super) struct Inspection<'a> {
    trace: &'a Trace,
    submitted: &'a Document,
    submitted_source: &'a str,
    working: String,
    dependencies: Vec<String>,
    pages: Vec<Value>,
    previews: Vec<(usize, Vec<String>)>,
    insertions: Vec<Insertion>,
    decrease_edits: usize,
    limit: u32,
    suggest: bool,
}

impl<'a> Inspection<'a> {
    pub(super) fn new(
        submitted: &'a Document,
        source: &'a str,
        limit: u32,
        suggest: bool,
        trace: &'a Trace,
    ) -> Self {
        Self {
            trace,
            submitted,
            submitted_source: source,
            working: source.to_owned(),
            dependencies: vec![],
            pages: vec![],
            previews: vec![],
            insertions: vec![],
            decrease_edits: 0,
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
        self.trace.case(None);
        let step = self.trace.start("goals", json!({"theorem":name}));
        let mut doc = parse(&self.working).inspect_err(|e| step.reject(e))?;
        let cases = close_cases(&doc.decls, name)
            .map_err(|e| crate::diagnostic("input", &self.working, e))
            .inspect_err(|e| step.reject(e))?;
        step.finish("ok", json!({"arms":cases.len()}));
        let start = self.previews.len();
        let mut pending: VecDeque<_> = cases.into_iter().map(|case| (case, start)).collect();
        let mut unblocked = true;
        let mut shared_edit = false;
        while let Some((mut case, revision)) = pending.pop_front() {
            if self.previews.len() != revision {
                // Reparse before considering a sibling so its offsets and
                // validated use positions still refer to one source revision.
                self.trace.case(Some(self.pages.len()));
                let step = self
                    .trace
                    .start("refresh", json!({"theorem":name,"arm":case.goal.case}));
                case = find_arm(&doc, &case).inspect_err(|e| step.reject(e))?;
                step.finish("ok", Value::Null);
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
            self.trace.case(Some(self.pages.len()));
            // A replay budget failure is not a final-goal search. No facts,
            // offers, or source slots beyond the failed transition are usable.
            if let Some(pos) = case.interrupted_at {
                self.trace
                    .start("prefix_replay", json!({"line":pos.line}))
                    .finish("exhausted", Value::Null);
                let mut page = self.page(doc, &case, &query::Query::default(), contingent);
                page["source_range"] = json!(
                    decrease::use_span(&self.working, doc, pos)
                        .and_then(|r| source::original(&self.insertions, r.start))
                        .and_then(|start| decrease::authored_span(self.submitted, start))
                );
                page["notes"] = json!(["Replay stopped before an editable proof goal."]);
                self.pages.push(page);
                return ArmResult::Done(false);
            }
            let (mut page, result) = if let Some((pos, text)) = &case.decrease {
                self.decrease(doc, &case, *pos, text, contingent)
            } else {
                let q = self.query(doc, &mut case);
                let mut page = self.page(doc, &case, &q, contingent);
                if !case.needs_search || !self.suggest {
                    if case.needs_search && has_more {
                        page["notes"] = json!(["Later queries pending until this spec checks."]);
                    }
                    self.pages.push(page);
                    return ArmResult::Done(!case.needs_search);
                }
                let result = self.suggest(doc, &case, &q, &mut page, solver);
                (page, result)
            };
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
                Ok((Progress::CompletedSplit, _)) => {
                    self.pages.push(page);
                    return ArmResult::Done(true);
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

    fn query(&self, doc: &Document, case: &mut CloseCase) -> query::Query {
        let plan = recursive::plan(
            &self.working,
            doc,
            &case.goal,
            case.needs_search,
            self.trace,
        );
        let step = self.trace.start(
            "query",
            json!({"needs_search":case.needs_search,"candidates":plan.calls.len()}),
        );
        let q = forward::offers(doc, &mut case.goal, &plan.targets)
            .and_then(|()| query::prepare(doc, &case.goal, self.limit, plan))
            .unwrap_or_else(query::Query::unavailable);
        step.finish(
            if q.script.is_empty() {
                "unavailable"
            } else {
                "ok"
            },
            json!({"bytes":q.script.len()}),
        );
        q
    }

    fn suggest(
        &mut self,
        doc: &mut Document,
        case: &CloseCase,
        q: &query::Query,
        page: &mut Value,
        solver: &mut Solver<'_>,
    ) -> Result<(Progress, Vec<CloseCase>), String> {
        let target = doc
            .slots
            .iter()
            .find(|s| s.matches(&case.goal))
            .ok_or("Missing source span for this case")?
            .insert;
        let edit = suggest_case(&self.working, doc, case, q, page, solver, self.trace)?;
        self.advance(doc, case, edit, EditTarget::Slot(target))
    }

    fn advance(
        &mut self,
        doc: &mut Document,
        case: &CloseCase,
        edit: Edit,
        target: EditTarget,
    ) -> Result<(Progress, Vec<CloseCase>), String> {
        let (EditTarget::Slot(at) | EditTarget::Decrease(at)) = target;
        let step = self
            .trace
            .start("edit_replay", json!({"offset":at,"steps":edit.steps}));
        let insertion = Insertion::read(&self.working, &edit.source, at)
            .ok_or("The proposed working was not an insertion at this goal.")
            .inspect_err(|e| step.reject(e))?;
        let proposed = parse(&edit.source).inspect_err(|e| step.reject(e))?;
        let cases = close_cases(&proposed.decls, &case.goal.theorem)
            .map_err(|error| error.message)
            .inspect_err(|e| step.reject(e))?;
        let progress = target
            .progress(case, &proposed, &cases, &edit.source, insertion)
            .inspect_err(|e| step.reject(e))?;
        let next = match progress {
            Progress::SameArm(index) => Some(&cases[index]),
            // Each arm retains the effects of the shared prefix.
            Progress::Branches => Some(&cases[0]),
            // Arm-local effects must never appear as common evidence.
            Progress::CompletedSplit => None,
            Progress::Pending => {
                let message = match target {
                    EditTarget::Slot(_) => "The proposed working did not discharge this goal.",
                    EditTarget::Decrease(_) => {
                        "The decrease did not check from the current proof prefix."
                    }
                };
                step.finish("rejected", json!({"error":message}));
                return Err(message.into());
            }
        };
        let count = edit.steps + usize::from(case.goal.check.is_some());
        let effects = next
            .into_iter()
            .flat_map(|arm| &arm.effects)
            .skip(case.effects.len())
            .take(count)
            .cloned()
            .collect();
        self.trace.edit(
            at,
            &edit.source[at..insertion.forward(at)],
            source::original(&self.insertions, at),
            step.id(),
        );
        step.finish("accepted", json!({"arms":cases.len()}));
        self.previews.push((self.pages.len(), effects));
        self.insertions.push(insertion);
        self.decrease_edits += usize::from(matches!(target, EditTarget::Decrease(_)));
        self.working = edit.source;
        *doc = proposed;
        Ok((progress, cases))
    }

    pub(super) fn into_pages(self) -> Vec<Value> {
        self.pages
    }

    pub(super) fn finish(
        mut self,
        source: &str,
        selected: Option<&str>,
    ) -> Result<(Vec<Value>, Option<String>), String> {
        self.trace.case(None);
        let mut proposal = None;
        if self.working != source {
            let step = self
                .trace
                .start("proposal_replay", json!({"selected":selected}));
            let doc = match parse(&self.working) {
                Ok(doc) => doc,
                Err(error) => {
                    step.reject(&error);
                    self.trace.interrupted(self.pages);
                    return Err(error);
                }
            };
            let checked = check(&doc.decls, selected);
            if let Err(error) = checked {
                step.finish("rejected", json!({"error":error.message}));
                return Ok((self.pages, None));
            }
            step.finish("checked", json!({"edits":self.insertions.len()}));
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
