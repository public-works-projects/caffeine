use super::{Binder, Reader, Term, append, array, name, symbol, term_symbol};
use crate::snapshot::parametric::sorts::Sort;
use serde_json::{Map, Value};
use std::collections::BTreeSet;

impl<'a> Reader<'a> {
    pub(super) fn quantifier(
        &mut self,
        quantifier: &str,
        [binders, body, meta]: [&'a Value; 3],
        scope: &mut Vec<Binder<'a>>,
        depth: usize,
    ) -> Result<Term<'a>, String> {
        let outer = scope.len();
        self.binders(binders, scope)?;
        let body = self.term(body, scope, depth)?;
        if body.sort != Sort::Named("Bool") {
            return Err("snapshot quantifier body must be Boolean".into());
        }
        let binders = scope[outer..]
            .iter()
            .map(|binder| format!("{}: {}", binder.name, binder.sort))
            .collect::<Vec<_>>()
            .join(", ");
        let metadata = self.metadata(meta, scope, depth)?;
        scope.truncate(outer);
        Ok(Term {
            text: format!("({quantifier} {binders}{metadata}. {})", body.text),
            sort: Sort::Named("Bool"),
        })
    }

    fn binders(&mut self, value: &'a Value, scope: &mut Vec<Binder<'a>>) -> Result<(), String> {
        let binders = array(value)?;
        if binders.is_empty() {
            return Err("empty snapshot quantifier binder group".into());
        }
        let mut names: BTreeSet<_> = scope.iter().map(|binder| binder.name.clone()).collect();
        for value in binders {
            let [head, sort] = array(value)? else {
                return Err("expected a snapshot binder and sort".into());
            };
            let mut label = term_symbol(name(head)?);
            if names.contains(&label) {
                label.push_str(&format!("@{}", scope.len()));
            }
            names.insert(label.clone());
            scope.push(Binder {
                name: label,
                sort: self.sorts.read(sort)?,
            });
        }
        Ok(())
    }

    fn metadata(
        &mut self,
        value: &'a Value,
        scope: &mut Vec<Binder<'a>>,
        depth: usize,
    ) -> Result<String, String> {
        let meta = value
            .as_object()
            .filter(|fields| fields.len() == 5)
            .ok_or("invalid snapshot quantifier metadata")?;
        let mut output = String::new();
        for key in ["qid", "skid"] {
            if let Some(identifier) = identifier(field(meta, key)?)? {
                append(&mut output, &format!(" @{key}({identifier})"))?;
            }
        }
        let weight = field(meta, "weight")?
            .as_u64()
            .ok_or("invalid snapshot quantifier weight")?;
        if weight != 1 {
            append(&mut output, &format!(" @weight({weight})"))?;
        }
        for value in array(field(meta, "patterns")?)? {
            let group = self
                .arguments(array(value)?, scope, depth)?
                .into_iter()
                .map(|term| term.text)
                .collect::<Vec<_>>()
                .join(", ");
            append(&mut output, &format!(" @trigger({group})"))?;
        }
        for value in array(field(meta, "no_patterns")?)? {
            let term = self.term(value, scope, depth)?;
            append(&mut output, &format!(" @no_pattern({})", term.text))?;
        }
        Ok(output)
    }
}

fn field<'a>(fields: &'a Map<String, Value>, key: &str) -> Result<&'a Value, String> {
    fields
        .get(key)
        .ok_or_else(|| format!("missing snapshot quantifier metadata '{key}'"))
}

fn identifier(value: &Value) -> Result<Option<String>, String> {
    match value {
        Value::Null => Ok(None),
        Value::String(text) => Ok(Some(symbol(text))),
        Value::Object(fields) if fields.len() == 1 => fields
            .get("int")
            .and_then(Value::as_u64)
            .map(|id| Some(format!("#{id}")))
            .ok_or_else(|| "invalid numeric snapshot identifier".into()),
        _ => Err("invalid snapshot identifier".into()),
    }
}
