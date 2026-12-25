//! R-POINT-01. Display the successful prefix at a source position. Only the
//! completed replay decides status. Cursor selection cannot change a proof.
mod fact;
mod occurrences;
mod tree;

use crate::program::Program;
use crate::{Diagnostic, Span, syntax::Spec};
use serde_json::{Value, json};

fn range(span: &Span) -> Value {
    json!({"start":span.start, "end":span.end})
}

fn parameters(spec: &Spec) -> Vec<Value> {
    spec.params
        .iter()
        .map(|p| json!({"name":p.name,"sort":p.sort,"span":range(&p.span)}))
        .collect()
}

impl Program<'_> {
    fn scope(&self, source: &str, offset: usize) -> Option<Value> {
        let proof = self.proofs.iter().find(|p| {
            p.span.contains(&offset)
                || (offset == source.len()
                    && p.span.end == offset
                    && !self.book.admitted.contains_key(p.name))
        })?;
        let spec = &self.book.specs[proof.name];
        let closed = self.book.admitted.contains_key(proof.name)
            && proof.close.as_ref().is_some_and(|s| s.end <= offset);
        Some(tree::scope(self, proof, spec, offset, closed))
    }

    pub fn report(&self, source: &str, offset: usize, error: Option<Diagnostic>) -> Value {
        let mut proved = Vec::new();
        for proof in &self.proofs {
            if let Some(deps) = self.book.admitted.get(proof.name) {
                let spec = &self.book.specs[proof.name];
                proved.push(json!({
                    "name":proof.name,
                    "parameters":parameters(spec),
                    "statement":spec.statement.to_string(),
                    "spec_span":range(&spec.span),
                    "statement_span":range(&spec.statement_span),
                    "postulates":deps,
                }));
            }
        }
        let status = error.as_ref().map_or("checked", |e| e.status);
        let repair = self.repair(source, error.as_ref());
        let can_suggest = matches!(repair, Ok(Some(_)));
        let diagnostic = |e: Diagnostic| json!({"message":e.message,"span":range(&e.span)});
        let mut reply = json!({
            "checker":"steps", "can_suggest":can_suggest, "status":status, "checked":status == "checked",
            "specs":proved, "postulates":self.postulates.keys().collect::<Vec<_>>(),
            "postulate_forms":self.postulates, "error": error.map(diagnostic),
            "offer_error": repair.err().map(diagnostic),
        });
        reply["scope"] = self.scope(source, offset).unwrap_or(Value::Null);
        reply
    }
}
