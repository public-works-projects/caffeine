//! Non-blocking diagnostics for the submitted file, independent of Z3.
use crate::{elaborate, parser::Document};
use caffeine_kernel::syntax::{DeclKind, ProofKind};
use std::collections::BTreeSet;

pub fn warnings(doc: &Document, selected: Option<&str>) -> Vec<String> {
    let mut result = vec![];
    for d in &doc.decls {
        let DeclKind::Theorem { proof, .. } = &d.kind else {
            continue;
        };
        if matches!(proof.kind, ProofKind::Todo) {
            result.push(format!(
                "Line {}: todo {} is assumed. Its proof is unfinished.",
                proof.pos.line, d.name
            ));
            continue;
        }
        if selected.is_some_and(|n| n != d.name) {
            continue;
        }
        let used: BTreeSet<_> = elaborate::globals(d)
            .iter()
            .map(|u| u.name.as_str())
            .collect();
        let mut seen = BTreeSet::new();
        for (pos, name) in doc
            .slots
            .iter()
            .filter(|s| s.theorem == d.name)
            .flat_map(|s| &s.allows)
        {
            if !seen.insert(pos.line) || used.contains(name.as_str()) {
                continue;
            }
            if doc
                .decls
                .iter()
                .any(|item| item.name == *name && matches!(item.kind, DeclKind::Def(..)))
                && used.iter().any(|id| {
                    id.strip_prefix(name)
                        .is_some_and(|part| part.starts_with('_'))
                })
            {
                continue;
            }
            result.push(format!(
                "Line {}: allow {name} is not needed by this proof of {}.",
                pos.line, d.name
            ));
        }
    }
    result
}
