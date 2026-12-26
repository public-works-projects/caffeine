//! R-POINT-01. Display the successful prefix at a source position. Only the
//! completed replay decides status. Cursor selection cannot change a proof.
mod fact;
mod occurrences;
mod room;
mod tree;

use crate::View;
use caffeine_language::{Diagnostic, Span, syntax::Spec};
use caffeine_proofs::standing::rests_on;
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

impl View<'_, '_> {
    fn scope(&self, source: &str, offset: usize) -> Option<Value> {
        let proof = self.proofs.iter().find(|p| {
            p.span.contains(&offset)
                || (offset == source.len() && p.span.end == offset && !p.checked)
        })?;
        let spec = &self.book.specs[proof.name];
        let closed = proof.checked && proof.close.as_ref().is_some_and(|s| s.end <= offset);
        Some(tree::scope(self, proof, spec, offset, closed))
    }

    pub fn report(&self, source: &str, offset: usize, error: Option<Diagnostic>) -> Value {
        let mut proved = Vec::new();
        let standing = self.book.standing.stands();
        for proof in self.proofs.iter().filter(|proof| proof.checked) {
            if let Some(deps) = rests_on(&standing, &proof.dependencies) {
                let spec = &self.book.specs[proof.name];
                proved.push(json!({
                    "name":proof.name,
                    "parameters":parameters(spec),
                    "statement":spec.statement.to_string(),
                    "spec_span":range(&spec.span),
                    "proof_span":range(&proof.span),
                    "statement_span":range(&spec.statement_span),
                    "postulates":deps,
                }));
            }
        }
        // One spec can have several proofs. Only the place tells them apart.
        let proofs = self.proofs.iter().map(|proof| {
            let waits = self.waits(proof, &standing);
            let checked = proof.checked && waits.is_empty();
            let mut row = json!({"spec":proof.name,"span":range(&proof.span),"checked":checked});
            if !waits.is_empty() {
                row["waits"] = json!(waits);
            }
            row
        });
        let proofs = proofs.collect::<Vec<_>>();
        let status = error.as_ref().map_or("checked", |e| e.status);
        let repair = self.repair(source, error.as_ref());
        let can_suggest = matches!(repair, Ok(Some(_)));
        let diagnostic = |e: Diagnostic| json!({"message":e.message,"span":range(&e.span)});
        let mut reply = json!({
            "checker":"caffeine", "can_suggest":can_suggest, "status":status, "checked":status == "checked",
            "specs":proved, "proofs":proofs, "postulates":self.book.standing.assumed().collect::<Vec<_>>(),
            "postulate_forms":self.postulates, "error": error.map(diagnostic),
            "offer_error": repair.err().map(diagnostic),
        });
        if status == "checked" && !self.book.definitions.is_empty() {
            reply["definitions"] = self.book.definitions.keys().copied().collect();
        }
        reply["scope"] = self.scope(source, offset).unwrap_or(Value::Null);
        reply
    }
}
