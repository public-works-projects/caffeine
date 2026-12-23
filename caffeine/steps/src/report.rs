//! R-POINT-01. Display the successful prefix at a source position. Only the
//! completed replay decides status. Cursor selection cannot change a proof.
use crate::program::Program;
use crate::replay::{Fact, Origin, Premise, Proof};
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
    fn fact(&self, proof: &Proof, fact: &Fact) -> Value {
        let (kind, reason, inputs) = match &fact.origin {
            Origin::Part { ordinal, source } => {
                let parent = &proof.facts[*source];
                return json!({"formula":fact.formula.to_string(), "span":range(&fact.span),
                    "reason_kind":"conjunct","reason":format!("part {}",ordinal+1),
                    "part":ordinal,"inputs":[input("conjunction",&parent.span)]});
            }
            Origin::Assume => ("assume", "assume".to_owned(), vec![]),
            Origin::Refl => ("reflexivity", "refl".to_owned(), vec![]),
            Origin::Application { reason, premises } => {
                let rule = &self.book.specs[reason.name];
                return application(
                    proof,
                    fact,
                    premises,
                    "application",
                    reason.to_string(),
                    input("rule", &rule.span),
                );
            }
            Origin::Implication { source, premises } => {
                let cited = &proof.facts[*source];
                return application(
                    proof,
                    fact,
                    premises,
                    "implication",
                    cited.formula.to_string(),
                    input("implication", &cited.span),
                );
            }
            Origin::Substitution {
                input: premise,
                equation,
            } => (
                "substitution",
                proof.facts[*equation].formula.to_string(),
                vec![
                    input("premise", &proof.facts[*premise].span),
                    input("equality", &proof.facts[*equation].span),
                ],
            ),
        };
        json!({"formula":fact.formula.to_string(), "span":range(&fact.span),
            "reason_kind":kind,"reason":reason, "inputs":inputs,"witnesses":[]})
    }

    fn scope(&self, source: &str, offset: usize) -> Option<Value> {
        let proof = self.proofs.iter().find(|p| {
            p.span.contains(&offset)
                || (offset == source.len()
                    && p.span.end == offset
                    && !self.book.admitted.contains_key(p.name))
        })?;
        let spec = &self.book.specs[proof.name];
        let visible = &proof.facts[..proof.facts.partition_point(|f| f.span.end <= offset)];
        let mut facts = vec![];
        let mut conjunctions = vec![];
        for fact in visible {
            let row = self.fact(proof, fact);
            if matches!(fact.formula, crate::syntax::Formula::And(_)) {
                conjunctions.push(row);
            } else {
                facts.push(row);
            }
        }
        let closed = self.book.admitted.contains_key(proof.name)
            && proof.close.as_ref().is_some_and(|s| s.end <= offset);
        let (goal, goal_span) = if closed {
            (None, None)
        } else if facts.is_empty() {
            (
                Some(spec.statement.to_string()),
                Some(range(&spec.statement_span)),
            )
        } else {
            (
                Some(spec.goal().to_string()),
                Some(range(&spec.conclusion_span)),
            )
        };
        let target = if visible.is_empty() {
            &spec.statement
        } else {
            spec.goal()
        };
        let goals =
            target
                .parts()
                .iter()
                .filter(|_| !closed)
                .map(|g| {
                    let used = crate::structural::support(visible, g);
                    let witnesses = used.iter().flatten().map(|&i|json!({
                "formula":visible[i].formula.to_string(),"span":range(&visible[i].span)
            })).collect::<Vec<_>>();
                    json!({"formula":g.to_string(),"met":used.is_some(),"witnesses":witnesses})
                })
                .collect::<Vec<_>>();
        Some(
            json!({"spec":proof.name,"goals":goals,"conjunctions":conjunctions,"span":range(&proof.span),"parameters":parameters(spec),
            "spec_span":range(&spec.span),"statement_span":range(&spec.statement_span),
            "goal":goal,"goal_span":goal_span,"facts":facts}),
        )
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
        let can_suggest = self.repair(source, error.as_ref()).is_some();
        let diagnostic = error.map(|e| json!({"message":e.message,"span":range(&e.span)}));
        json!({
            "checker":"steps", "can_suggest":can_suggest, "status":status, "checked":status == "checked",
            "specs":proved, "postulates":self.postulates.keys().collect::<Vec<_>>(),
            "postulate_forms":self.postulates, "error": diagnostic,
            "scope":self.scope(source, offset),
        })
    }
}

fn input(kind: &str, span: &Span) -> Value {
    json!({"kind":kind, "start":span.start, "end":span.end})
}

fn application(
    proof: &Proof,
    fact: &Fact,
    premises: &[Premise],
    kind: &str,
    reason: String,
    citation: Value,
) -> Value {
    let mut inputs = Vec::new();
    let mut needed = Vec::new();
    let mut witnesses = Vec::new();
    for premise in premises {
        // One alternative of a disjunction may take several facts together.
        // Null continues the same condition without repeating its entire text.
        let mut condition = Some(premise.needed.to_string());
        for &index in &premise.witnesses {
            let witness = &proof.facts[index];
            inputs.push(input("premise", &witness.span));
            needed.push(condition.take());
            witnesses.push(witness.formula.to_string());
        }
    }
    inputs.push(citation);
    json!({"formula":fact.formula.to_string(), "span":range(&fact.span),
        "reason_kind":kind,"reason":reason,"inputs":inputs,"witnesses":witnesses,"needed":needed})
}
