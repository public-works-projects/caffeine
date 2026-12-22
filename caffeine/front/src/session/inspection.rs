//! Walk each arm against its current, independently replayed prefix.
use super::suggestions::{Edit, suggest_case};
use super::{
    CloseCase, Document, Solver, check, close_cases, forward, hints, parse, query, recursive,
};
use serde_json::{Value, json};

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
        let mut unblocked = true;
        for mut case in cases {
            if self.previews.len() > start {
                // Reparse before considering a sibling so its offsets and
                // validated use positions still refer to one source revision.
                case = find_arm(&doc, &case)?;
            }
            unblocked &= self.arm(&mut doc, case, has_more, solver);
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
    ) -> bool {
        let mut contingent = false;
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
                return !case.needs_search;
            }
            let result = suggest_case(&self.working, doc, &case, &q, &mut page, solver)
                .and_then(|edit| self.advance(doc, &case, edit));
            match result {
                Ok(next) => {
                    self.pages.push(page);
                    if !next.needs_search {
                        return true;
                    }
                    case = next;
                    contingent = true;
                }
                Err(error) => {
                    page["lines"] = json!([]);
                    page["notes"] = json!([error]);
                    self.pages.push(page);
                    return false;
                }
            }
        }
    }

    fn advance(
        &mut self,
        doc: &mut Document,
        case: &CloseCase,
        edit: Edit,
    ) -> Result<CloseCase, String> {
        let proposed = parse(&edit.source)?;
        let next = find_arm(&proposed, case)?;
        if edit.source == self.working || !hints::discharged(case.goal.check, &next) {
            return Err("The proposed working did not discharge this goal.".into());
        }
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
        Ok(next)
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
