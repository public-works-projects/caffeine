//! Export a typed case for untrusted discovery.
use super::Context;
use crate::core::Term;
use crate::{Names, Obligation};
use std::collections::BTreeMap;

impl Context<'_> {
    pub(super) fn export(
        &self,
        theorem: &str,
        case: Option<&str>,
        goal: &Term,
        globals: &BTreeMap<String, Term>,
        mut normalize: impl FnMut(Option<&str>, &Term) -> Term,
    ) -> Obligation {
        let reserved = self.reserved_names(theorem);
        let hypotheses = self
            .proofs
            .iter()
            .map(|(name, fact)| (name.clone(), normalize(Some(name), fact).to_expr(&reserved)))
            .collect();
        Obligation {
            theorem: theorem.into(),
            case: case.map(String::from),
            locals: self.locals.clone(),
            globals: globals
                .iter()
                .map(|(name, term)| (name.clone(), term.to_expr(&reserved)))
                .collect(),
            hypotheses,
            goal: normalize(None, goal).to_expr(&reserved),
            original: self.pretty_sequent(goal),
            signatures: self.theory.env.signatures(),
            reserved,
        }
    }

    pub(super) fn reserved_names(&self, theorem: &str) -> Names {
        self.theory
            .env
            .names()
            .chain(self.locals.keys())
            .chain(self.proofs.keys())
            .chain(self.theory.facts.keys())
            .map(String::clone)
            .chain(["Bool".into(), "false".into(), theorem.into()])
            .collect()
    }

    fn pretty_sequent(&self, goal: &Term) -> String {
        let assumptions = self
            .locals
            .iter()
            .map(|(name, sort)| format!("{name}: {sort}"))
            .chain(
                self.proofs
                    .iter()
                    .map(|(name, fact)| format!("{name}: {fact}")),
            )
            .collect::<Vec<_>>()
            .join(", ");
        if assumptions.is_empty() {
            format!("⊢ {goal}")
        } else {
            format!("{assumptions} ⊢ {goal}")
        }
    }
}

#[cfg(test)]
mod tests;
