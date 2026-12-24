use super::range;
use crate::Span;
use crate::program::Program;
use crate::replay::ids;
use crate::replay::{Fact, Notice, Origin, Proof};
use serde_json::{Value, json};

impl Program<'_> {
    pub(super) fn fact(&self, proof: &Proof, fact: &Fact) -> Value {
        let (kind, reason, inputs) = match &fact.origin {
            Origin::Part { .. } | Origin::IffDirection { .. } => return projection(proof, fact),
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
                (
                    "opened",
                    "opened".to_owned(),
                    vec![
                        input("implication", &cited.span),
                        input("assumption", &premise.span),
                    ],
                )
            }
            Origin::Clash {
                pivot, witnesses, ..
            } => (
                "clash",
                format!("lnc({pivot})"),
                witnesses
                    .iter()
                    .map(|w| input("premise", &proof.facts[w.id].span))
                    .collect(),
            ),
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
        json!({"formula":fact.formula.to_string(), "span":range(&fact.span),
            "reason_kind":kind,"reason":reason, "inputs":inputs,"witnesses":[]})
    }
}

fn input(kind: &str, span: &Span) -> Value {
    json!({"kind":kind, "start":span.start, "end":span.end})
}

fn notices(fact: &Fact) -> Vec<Value> {
    fact.notices.iter().map(|notice|match notice{
        Notice::Already(ids)=>json!({"code":"already_in_scope","severity":"info",
          "message":format!("{} is already in scope",fact.formula),
          "span":range(&fact.span),"witnesses":ids}),
        Notice::IdleCover{assumptions,witnesses}=>json!({"code":"vacuous_cover","severity":"warning",
          "message":format!("Both cases use the earlier proof of {}. Neither assumption is needed.",fact.formula),
          "span":range(&fact.span),"assumptions":assumptions,"witnesses":witnesses}),
    }).collect()
}

fn projection(proof: &Proof, fact: &Fact) -> Value {
    match &fact.origin {
        Origin::Part { ordinal, source } => {
            let parent = &proof.facts[*source];
            json!({"formula":fact.formula.to_string(), "span":range(&fact.span),
                    "reason_kind":"conjunct","reason":format!("part {}",ordinal+1),
                    "part":ordinal,"inputs":[input("conjunction",&parent.span)]})
        }
        Origin::IffDirection { source, reverse } => {
            let parent = &proof.facts[*source];
            let direction = if *reverse { "reverse" } else { "forward" };
            json!({"formula":fact.formula.to_string(), "span":range(&fact.span),
                    "reason_kind":"iff_direction","reason":direction,"direction":direction,
                    "inputs":[input("equivalence",&parent.span)]})
        }

        _ => unreachable!(),
    }
}

pub(super) fn evidence(row: &mut Value, fact: &Fact) {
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
                row["premise_rebinding"] = json!(binding);
            }
            cited = ids(uses);
            partners.extend(groups.iter().map(|g| ids(g)));
        }
        Application {
            partners: groups, ..
        } => {
            partners.extend(groups.iter().map(|g| ids(g)));
        }
        Clash {
            witnesses, split, ..
        } => {
            partners.push(ids(&witnesses[..*split]));
            partners.push(ids(&witnesses[*split..]));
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
        Part { .. } | IffDirection { .. } | Opened { .. } => return,
    }
    row["notices"] = Value::Array(notices(fact));
    row["reading"] = reading;
    row["cited"] = json!(cited);
    row["partners"] = json!(partners);
}
