use super::{CloseCase, Document, Inspection, Value, json, query, source};

impl Inspection<'_> {
    pub(super) fn page(
        &self,
        doc: &Document,
        case: &CloseCase,
        q: &query::Query,
        contingent: bool,
    ) -> Value {
        let mut page = initial(case, q, self.submitted, &self.dependencies, contingent);
        if case.goal.check.is_some() && !self.insertions.is_empty() {
            // Inserted decrease checks change later ordinals. Keep an authored
            // checkpoint's range and ordinal in submitted coordinates.
            let slot = doc.slots.iter().find(|slot| slot.matches(&case.goal));
            let original =
                slot.and_then(|slot| source::original(&self.insertions, slot.body_start));
            let submitted = self.submitted.slots.iter().find(|slot| {
                slot.check.is_some()
                    && Some(slot.body_start) == original
                    && slot.theorem == case.goal.theorem
                    && slot.case == case.goal.case
            });
            page["source_range"] = json!(submitted.map(|slot| slot.body_start..slot.body_end));
            page["check_index"] = json!(submitted.and_then(|slot| slot.check));
        }
        page
    }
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
