//! Export a typed case for untrusted discovery.
use super::Context;
use crate::core::{Locals, Term};
use crate::syntax::{Expr, Pos};
use crate::{Names, Obligation};

impl Context<'_> {
    pub(super) fn export(
        &self,
        theorem: &str,
        case: Option<&str>,
        goal: &Term,
        locals: Locals,
        instances: Vec<(Pos, String, Vec<Expr>)>,
    ) -> Obligation {
        let mut reserved = self.reserved_names(theorem);
        reserved.extend(locals.keys().cloned());
        // Reification reserves the names in each term. The larger namespace
        // guards fresh edits without altering formulas when it grows.
        let term_names = Names::new();
        let hypotheses = self
            .proofs
            .iter()
            .map(|(name, fact)| (name.clone(), fact.to_expr(&term_names)))
            .collect();
        Obligation {
            theorem: theorem.into(),
            case: case.map(String::from),
            check: None,
            locals,
            globals: self
                .theory
                .facts
                .iter()
                .map(|(name, fact)| (name.clone(), fact.statement.to_expr(&term_names)))
                .collect(),
            definitions: self.theory.definitions.clone(),
            instances,
            hypotheses,
            goal: goal.to_expr(&term_names),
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
            .chain(
                self.group
                    .iter()
                    .flat_map(|group| group.names())
                    .map(str::to_owned),
            )
            .chain(["Bool".into(), "false".into(), theorem.into()])
            .collect()
    }

    pub(super) fn pretty_sequent(&self, goal: &impl std::fmt::Display) -> String {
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
