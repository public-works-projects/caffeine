//! Source dependencies for Studio. An open proof's list describes submitted
//! uses only. Pending statements have the same logical force as postulates.
use crate::{elaborate, parser::Document};
use caffeine_kernel::syntax::{DeclKind, ProofKind};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default, Clone)]
struct Assumptions<'a> {
    postulates: BTreeSet<&'a str>,
    todo: BTreeSet<&'a str>,
}

impl Assumptions<'_> {
    fn attach(&self, value: &mut Value) {
        value["postulates"] = json!(self.postulates);
        value["todo"] = json!(self.todo);
    }
}

pub(crate) fn attach(doc: &Document, value: &mut Value, trace: &crate::trace::Trace) {
    let mut file = Assumptions::default();
    let mut by_name = BTreeMap::new();
    for d in &doc.decls {
        let mut deps = Assumptions::default();
        let name = d.name.as_str();
        match &d.kind {
            DeclKind::Axiom(..) => {
                file.postulates.insert(name);
                deps.postulates.insert(name);
            }
            DeclKind::Theorem { proof, .. } if matches!(proof.kind, ProofKind::Todo) => {
                file.todo.insert(name);
                deps.todo.insert(name);
            }
            _ => continue,
        }
        by_name.insert(name, deps);
    }
    file.attach(value);
    // Every proof in a recursive component relies on the whole component.
    let proofs = crate::termination::proofs(doc);
    for group in elaborate::groups(&proofs) {
        let mut deps = Assumptions::default();
        for &i in &group {
            for item in elaborate::globals(proofs[i]) {
                if let Some(used) = by_name.get(caffeine_kernel::syntax::Applied::owner(&item.name))
                {
                    deps.todo.extend(&used.todo);
                    deps.postulates.extend(&used.postulates);
                }
            }
        }
        for i in group {
            by_name.insert(proofs[i].name.as_str(), deps.clone());
        }
    }
    crate::termination::attach(doc, value, trace);
    value["warnings"] = json!(crate::warnings(doc, None));
    for (list, key) in [("specs", "name"), ("cases", "theorem")] {
        if let Some(rows) = value.get_mut(list).and_then(Value::as_array_mut) {
            for row in rows {
                if let Some(deps) = row[key].as_str().and_then(|s| by_name.get(s)) {
                    deps.attach(row);
                }
            }
        }
    }
    value["assumptions"] = Value::Object(
        by_name
            .into_iter()
            .map(|(name, deps)| {
                (
                    name.to_owned(),
                    json!({"postulates":deps.postulates,"todo":deps.todo}),
                )
            })
            .collect(),
    );
}
