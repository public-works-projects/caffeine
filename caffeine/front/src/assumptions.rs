//! Source dependencies for Studio. An open proof's list describes submitted
//! uses only. The kernel independently checks transitive pending assumptions.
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

pub(crate) fn attach(doc: &Document, value: &mut Value) {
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
            DeclKind::Theorem { .. } => {
                for item in elaborate::globals(d) {
                    if let Some(used) = by_name.get(item.name.as_str()) {
                        let used: &Assumptions<'_> = used;
                        deps.todo.extend(&used.todo);
                        deps.postulates.extend(&used.postulates);
                    }
                }
            }
            _ => continue,
        }
        by_name.insert(name, deps);
    }
    file.attach(value);
    for (list, key) in [("theorems", "name"), ("cases", "theorem")] {
        if let Some(rows) = value[list].as_array_mut() {
            for row in rows {
                if let Some(deps) = row[key].as_str().and_then(|s| by_name.get(s)) {
                    deps.attach(row);
                    if !deps.todo.is_empty() {
                        row["checked"] = json!(false);
                    }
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
