use super::range;
use crate::Span;
use crate::program::Program;
use crate::replay::{Fact, Origin, Premise, Proof};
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
                    .map(|&id| input("premise", &proof.facts[id].span))
                    .collect(),
            ),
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
            Origin::Implication {
                source,
                premises,
                citation,
                ..
            } => {
                let cited = &proof.facts[*source];
                let kind = if matches!(cited.formula, crate::syntax::Formula::Implies(..)) {
                    "implication"
                } else {
                    "local"
                };
                return application(
                    proof,
                    fact,
                    premises,
                    kind,
                    citation.clone(),
                    input(kind, &cited.span),
                );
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
    let mut reading = row["reason_kind"].clone();
    match &fact.origin {
        Selected {
            cited: ids,
            partners: groups,
            ..
        } => {
            cited.clone_from(ids);
            partners.clone_from(groups);
        }
        Application { premises, .. } | Implication { premises, .. } => {
            if let Implication {
                source,
                via,
                residual,
                ..
            } = &fact.origin
            {
                cited.push(*source);
                cited.extend(via);
                if *residual {
                    reading = json!("residual")
                }
            }
            partners.extend(premises.iter().map(|p| p.witnesses.clone()));
        }
        Clash {
            witnesses, split, ..
        } => {
            partners.push(witnesses[..*split].to_vec());
            partners.push(witnesses[*split..].to_vec());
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
    row["reading"] = reading;
    row["cited"] = json!(cited);
    row["partners"] = json!(partners);
}
