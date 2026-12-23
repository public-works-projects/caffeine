//! Non-blocking diagnostics for the submitted file, independent of Z3.
mod ordered;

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
            ordered::warn(proof, &mut result);
            unused(doc, &d.name, &mut result);
        }
    }
    result
}

// Match exact clause families from the checked theory. A shared line
// is unused only when no arm inheriting that line used its facts.
fn unused(doc: &Document, theorem: &str, result: &mut Vec<String>) {
    let slots = doc
        .slots
        .iter()
        .filter(|s| s.theorem == theorem && s.check.is_none());
    let arms: Vec<_> = slots
        .filter_map(|slot| {
            let events = doc.search_events(theorem, slot.case.as_deref());
            (!events.is_empty()).then_some((&slot.case, events))
        })
        .collect();
    if arms.is_empty() {
        return;
    }
    let Ok(cases) = close_cases(&doc.decls, theorem) else {
        return;
    };
    let mut used = BTreeMap::new();
    for (name, events) in arms {
        let Some(case) = cases.iter().find(|c| &c.goal.case == name) else {
            continue;
        };
        // Only a use after the offer and before its next reset can use
        // that offer. An occurrence inherited by several arms counts once.
        let mut end = usize::MAX;
        for (pos, name) in events.into_iter().rev() {
            let Some(name) = name else {
                end = pos.line;
                continue;
            };
            let ids = case
                .goal
                .definitions
                .get(&name)
                .map_or_else(|| std::slice::from_ref(&name), Vec::as_slice);
            let matched = case.open.is_some()
                || case.goal.instances.iter().any(|(at, id, _)| {
                    pos.line < at.line
                        && at.line < end
                        && ids
                            .iter()
                            .any(|s| s == caffeine_kernel::syntax::Applied::owner(id))
                });
            *used.entry((pos.line, name)).or_insert(false) |= matched;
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
