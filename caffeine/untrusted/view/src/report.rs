//! R-POINT-01. Display the successful prefix at a source position. Only the
//! completed replay decides status. Cursor selection cannot change a proof.
mod fact;
mod occurrences;
mod room;
mod tree;

use crate::{View, misspelt::Hint};
use caffeine_language::{Diagnostic, Span, syntax::Spec};
use caffeine_proofs::{program::Waits, replay::Proof, standing::rests_on};
use serde_json::{Value, json};

fn range(span: &Span) -> Value {
    json!({"start":span.start, "end":span.end})
}

fn diagnostic(e: &Diagnostic) -> Value {
    json!({"message":e.message,"span":range(&e.span)})
}

fn parameters(spec: &Spec) -> Vec<Value> {
    spec.params
        .iter()
        .map(|p| json!({"name":p.name,"sort":p.sort.to_string(),"span":range(&p.span)}))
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

    /// `repair` is what the finder can do at the first mistake.
    pub fn report(
        &self,
        source: &str,
        offset: usize,
        error: Option<Diagnostic>,
        repair: caffeine_language::Result<Option<bool>>,
    ) -> Value {
        let mut proved = Vec::new();
        let waits = Waits::new(self);
        let done = |proof: &&Proof| proof.checked && waits.directly(proof).is_empty();
        for proof in self.proofs.iter().filter(done) {
            if let Some(deps) = rests_on(&waits.standing, &proof.dependencies) {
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
            let open = waits.directly(proof);
            let checked = proof.checked && open.is_empty();
            let status = match &proof.error {
                Some(error) => error.status,
                None if checked => "checked",
                None => "waiting",
            };
            let mut row = json!({
                "spec":proof.name, "span":range(&proof.span), "checked":checked, "status":status,
                "error":proof.error.as_ref().map(diagnostic),
            });
            if !open.is_empty() {
                row["waits"] = json!(open);
                row["unfinished"] = json!(waits.at_the_root(proof));
            }
            (proof.span.start, row)
        });
        let broken = self.broken.iter().map(|proof| {
            let row = json!({
                "spec":proof.name, "span":range(&proof.span), "checked":false,
                "status":proof.error.status, "error":diagnostic(&proof.error),
            });
            (proof.span.start, row)
        });
        let mut proofs = proofs.chain(broken).collect::<Vec<_>>();
        proofs.sort_by_key(|row| row.0);
        let proofs: Vec<_> = proofs.into_iter().map(|row| row.1).collect();
        let status = error.as_ref().map_or("checked", |e| e.status);
        let can_suggest = matches!(repair, Ok(Some(_)));
        let mut reply = json!({
            "checker":"caffeine", "can_suggest":can_suggest, "status":status, "checked":status == "checked",
            "specs":proved, "proofs":proofs, "postulates":self.book.standing.assumed().collect::<Vec<_>>(),
            "postulate_forms":self.postulates, "error": error.as_ref().map(diagnostic),
            "offer_error": repair.err().as_ref().map(diagnostic),
        });
        let missing: Vec<_> = self.not_started().map(|spec| spec.name).collect();
        if !missing.is_empty() {
            reply["not_started"] = json!(missing);
        }
        if let Some(stopped) = &self.stopped {
            reply["stopped"] = diagnostic(stopped);
        }
        if !self.book.meanings.is_empty() {
            self.defined(&waits, &mut reply);
        }
        let hints = crate::misspelt::hints(source);
        if !hints.is_empty() {
            let row = |hint: Hint| json!({"message":hint.message, "span":range(&hint.span)});
            reply["hints"] = hints.into_iter().map(row).collect();
        }
        reply["scope"] = self.scope(source, offset).unwrap_or(Value::Null);
        reply
    }

    // Until its steps are shown to agree, a function is not defined.
    fn defined(&self, waits: &Waits, reply: &mut Value) {
        let meanings = self.book.meanings.iter();
        let said = meanings
            .clone()
            .filter(|(_, meaning)| !meaning.by.is_empty())
            .filter(|(_, meaning)| rests_on(&waits.standing, &meaning.valid).is_some());
        reply["definitions"] = said.map(|(name, _)| *name).collect();
        let rows = meanings.map(|(name, meaning)| {
            let stands = |name: &&str| waits.standing.contains_key(*name);
            let total = meaning.total.filter(stands);
            let gaps = |gaps| total.map_or(json!(gaps), |_| json!([]));
            let mut row = json!({
                "name":name, "by":meaning.by, "idle":meaning.idle, "gaps":gaps(&meaning.gaps),
                "unsure":gaps(&meaning.unsure), "spare":meaning.spare,
            });
            if let Some(total) = total {
                row["total"] = json!(total);
            }
            let open: Vec<_> = waits.totals(name).collect();
            if !open.is_empty() {
                row["unfinished"] = json!(open);
            }
            if let Some(covers) = &meaning.covers {
                let inputs: Vec<_> = covers.params.iter().map(|input| input.name).collect();
                row["covers"] = json!({"inputs":inputs, "statement":covers.says.to_string()});
            }
            if !meaning.valid.is_empty() {
                row["valid"] = json!(meaning.valid);
                let open = meaning.valid.iter().copied().filter(|name| !stands(name));
                row["waits"] = open.collect();
                row["postulates"] = json!(rests_on(&waits.standing, &meaning.valid));
            }
            row
        });
        reply["defined"] = rows.collect();
    }
}
