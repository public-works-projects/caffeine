//! A later statement may guide discovery. Type-check its statement in
//! isolation. Neither this temporary view nor its assumptions reach replay.
use crate::parser::Document;
use caffeine_kernel::{
    Obligation, close_cases,
    syntax::{DeclKind, ProofKind},
};
use std::collections::BTreeSet;

pub(super) fn offers(
    doc: &Document,
    goal: &mut Obligation,
    recursive: &BTreeSet<String>,
) -> Result<(), String> {
    let names: BTreeSet<_> = doc
        .slots
        .iter()
        .filter(|s| s.theorem == goal.theorem && s.case == goal.case)
        .flat_map(|s| &s.allows)
        .map(|(_, n)| n.as_str())
        .filter(|n| !recursive.contains(*n))
        .filter(|n| !goal.globals.contains_key(*n) && !goal.definitions.contains_key(*n))
        .collect();
    if names.is_empty() {
        return Ok(());
    }
    let index = doc
        .decls
        .iter()
        .position(|d| d.name == goal.theorem)
        .ok_or("Missing target")?;
    let mut view = doc.decls[..index].to_vec();
    for later in &doc.decls[index + 1..] {
        if names.contains(later.name.as_str()) {
            let mut offered = later.clone();
            if let DeclKind::Theorem { proof, .. } = &mut offered.kind {
                proof.kind = ProofKind::Todo;
                view.push(offered);
            }
        }
    }
    if view.len() == index {
        return Ok(());
    }
    view.push(doc.decls[index].clone());
    let mut cases = close_cases(&view, &goal.theorem).map_err(|e| e.message)?;
    let case = cases
        .iter_mut()
        .find(|c| c.goal.case == goal.case)
        .ok_or("Missing case")?;
    for name in names {
        if let Some(expr) = case.goal.globals.remove(name) {
            goal.globals.insert(name.to_owned(), expr);
        }
    }
    Ok(())
}
