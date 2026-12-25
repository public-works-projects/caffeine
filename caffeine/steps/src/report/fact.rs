use super::{occurrences::Occurrences, range};
use crate::Span;
use crate::program::Program;
use crate::replay::ids;
use crate::replay::{Fact, Notice, Origin, Proof};
use serde_json::{Value, json};

impl Program<'_> {
    pub(super) fn fact(&self, proof: &Proof, fact: &Fact) -> Value {
        let (kind, reason, inputs) = match &fact.origin {
            Origin::Conditional { .. } => unreachable!("private proof input"),
            Origin::Part { source, ordinal } => {
                let parent = &proof.facts[*source];
                return json!({"formula":fact.formula.to_string(), "span":range(&fact.span),
                    "reason_kind":"conjunct","reason":format!("part {}",ordinal+1),
                    "part":ordinal,"inputs":[input("conjunction",&parent.span)]});
            }
            Origin::Selected {
                reading, citation, ..
            } => (
                *reading,
                citation.clone(),
                fact.sources()
                    .into_iter()
                    .map(|id| input("premise", &proof.facts[id].span))
                    .collect(),
            ),
            Origin::Assume => ("assume", "assume".to_owned(), vec![]),
            Origin::Opened { source, assumption } => {
                let cited = &proof.facts[*source];
                let premise = &proof.facts[*assumption];
                let kind = if matches!(cited.formula, crate::syntax::Formula::Iff(..)) {
                    "equivalence"
                } else {
                    "implication"
                };
                (
                    "opened",
                    "opened".to_owned(),
                    vec![input(kind, &cited.span), input("assumption", &premise.span)],
                )
            }
            Origin::Refl => ("reflexivity", "refl".to_owned(), vec![]),
            Origin::Application { reason, partners } => {
                let rule = &self.book.specs[reason.name];
                let mut inputs = vec![];
                let mut witnesses = vec![];
                for w in partners.iter().flatten() {
                    let f = &proof.facts[w.id];
                    inputs.push(input("premise", &f.span));
                    witnesses.push(f.formula.to_string());
                }
                inputs.push(input("rule", &rule.span));
                return json!({"formula":fact.formula.to_string(), "span":range(&fact.span),
                    "reason_kind":"application","reason":reason.to_string(),"inputs":inputs,
                    "needed":witnesses,"witnesses":witnesses});
            }
            Origin::Substitution {
                input: premise,
                equation,
                ..
            } => (
                "substitution",
                proof.facts[*equation].formula.to_string(),
                vec![
                    input("premise", &proof.facts[*premise].span),
                    input("equality", &proof.facts[*equation].span),
                ],
            ),
            Origin::Equivalence {
                input: premise,
                equivalence,
                ..
            } => (
                "equivalence",
                proof.facts[*equivalence].formula.to_string(),
                vec![
                    input("premise", &proof.facts[*premise].span),
                    input("equivalence", &proof.facts[*equivalence].span),
                ],
            ),
        };
        let mut row = json!({"formula":fact.formula.to_string(), "span":range(&fact.span),
            "reason_kind":kind,"reason":reason, "inputs":inputs,"witnesses":[]});
        if let Some(rule) = proof.lifted_rule(fact) {
            let inputs = row["inputs"].as_array_mut().expect("a list");
            inputs.push(input("rule", &self.book.specs[rule.name].span));
            row["rule"] = Value::from(rule.to_string());
        }
        row
    }
}

fn input(kind: &str, span: &Span) -> Value {
    json!({"kind":kind, "start":span.start, "end":span.end})
}

fn idle(fact: &Fact) -> String {
    let more = matches!(&fact.origin, Origin::Selected { partners, .. } if partners.len() > 2);
    let (cases, assumption) = match more {
        true => ("All", "No"),
        false => ("Both", "Neither"),
    };
    let formula = &fact.formula;
    format!("{cases} cases use the earlier proof of {formula}. {assumption} assumption is needed.")
}

fn notices(fact: &Fact, public: &Occurrences) -> Vec<Value> {
    fact.notices.iter().map(|notice|match notice{
        Notice::Already(ids)=>json!({"code":"already_in_scope","severity":"info",
          "message":format!("{} is already in scope",fact.formula),
          "span":range(&fact.span),"witnesses":public.list(ids)}),
        Notice::IdleCover{assumptions,witnesses}=>json!({"code":"vacuous_cover","severity":"warning",
          "message":idle(fact),
          "span":range(&fact.span),"assumptions":public.list(assumptions),"witnesses":public.list(witnesses)}),
    }).collect()
}

pub(super) fn evidence(row: &mut Value, fact: &Fact, public: &Occurrences, proof: &Proof) {
    use Origin::*;
    let mut cited = vec![];
    let mut partners = vec![];
    let reading = row["reason_kind"].clone();
    match &fact.origin {
        Selected {
            cited: uses,
            premise_rebinding,
            partners: groups,
            ..
        } => {
            if let Some(binding) = premise_rebinding {
                row["premise_rebinding"] = json!(binding.map(|id| public.id(id)));
            }
            cited = ids(uses);
            partners.extend(groups.iter().map(|g| ids(g)));
        }
        Application {
            partners: groups, ..
        } => {
            partners.extend(groups.iter().map(|g| ids(g)));
        }
        Substitution { input, equation }
        | Equivalence {
            input,
            equivalence: equation,
        } => {
            cited.push(*equation);
            partners.push(vec![*input]);
        }
        Refl | Assume => (),
        Part { .. } | Opened { .. } | Conditional { .. } => return,
    }
    row["notices"] = Value::Array(notices(fact, public));
    row["reading"] = reading;
    row["cited"] = json!(public.witnesses(proof, &cited));
    row["partners"] = Value::Array(
        partners
            .iter()
            .map(|g| json!(public.witnesses(proof, g)))
            .collect(),
    );
}
