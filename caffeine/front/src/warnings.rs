//! Non-blocking diagnostics for the submitted file, independent of Z3.
use crate::parser::Document;
use caffeine_kernel::{
    close_cases,
    syntax::{DeclKind, ProofKind},
};
use std::collections::BTreeMap;

pub fn warnings(doc: &Document, selected: Option<&str>) -> Vec<String> {
    let mut result = vec![];
    for (name, missing) in crate::termination::partial(doc) {
        result.push(format!(
            "Definition {name} has no equation for {}. Its value there is unspecified.",
            missing.join(", ")
        ));
    }
    for d in &doc.decls {
        let DeclKind::Theorem { proof, .. } = &d.kind else {
            continue;
        };
        if matches!(proof.kind, ProofKind::Todo) {
            result.push(format!(
                "Line {}: todo {} is assumed. Its proof is unfinished.",
                proof.pos.line, d.name
            ));
        } else if selected.is_none_or(|n| n == d.name) {
            unused(doc, &d.name, &mut result);
        }
    }
    result
}

// Match exact clause families from the checked theory. A shared line
// is unused only when no arm inheriting that line used its facts.
fn unused(doc: &Document, theorem: &str, result: &mut Vec<String>) {
    let slots: Vec<_> = doc
        .slots
        .iter()
        .filter(|s| s.theorem == theorem && !s.allows.is_empty())
        .collect();
    if slots.is_empty() {
        return;
    }
    let Ok(cases) = close_cases(&doc.decls, theorem) else {
        return;
    };
    let mut used = BTreeMap::new();
    for slot in slots {
        let Some(case) = cases.iter().find(|c| c.goal.case == slot.case) else {
            continue;
        };
        for (pos, name) in &slot.allows {
            let matched = used.entry((pos.line, name)).or_insert(false);
            let ids = case
                .goal
                .definitions
                .get(name)
                .map_or_else(|| std::slice::from_ref(name), Vec::as_slice);
            *matched |= case.open.is_some()
                || case
                    .goal
                    .instances
                    .iter()
                    .any(|(_, id, _)| ids.contains(id));
        }
    }
    for ((line, name), matched) in used {
        if !matched {
            result.push(format!(
                "Line {line}: allow {name} is not needed by this proof of {theorem}."
            ));
        }
    }
}
