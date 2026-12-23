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
        let term_names = self.theory.env.rigids().iter().cloned().collect();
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
                .map(|(name, fact)| {
                    let formals = fact.sort_params.iter().cloned().collect();
                    (name.clone(), fact.statement.to_expr(&formals))
                })
                .collect(),
            definitions: self.theory.definitions.clone(),
            instances,
            hypotheses,
            goal: goal.to_expr(&term_names),
            original: self.pretty_sequent(&goal.display_in(&term_names)),
            signatures: self.theory.env.signatures(),
            reserved,
        }
    }

    // Keep the declared schemes and the concrete ranks needed for term
    // rendering. Every occurrence here belongs to this proof environment.
    pub(super) fn export_applied_ranks(&self, ob: &mut Obligation) {
        for name in &self.arm_heads {
            if let Some(rank) = self.theory.env.applied_rank(name) {
                ob.signatures.insert(name.clone(), rank);
            }
        }
        let mut pending = ob
            .hypotheses
            .values()
            .chain([&ob.goal])
            .chain(ob.instances.iter().flat_map(|(_, _, facts)| facts))
            .collect::<Vec<_>>();
        while let Some(expr) = pending.pop() {
            match expr {
                Expr::Name(name) | Expr::App(name, _) => {
                    if !ob.signatures.contains_key(name)
                        && let Some(rank) = self.theory.env.applied_rank(name)
                    {
                        ob.signatures.insert(name.clone(), rank);
                    }
                    if let Expr::App(_, args) = expr {
                        pending.extend(args);
                    }
                }
                Expr::Eq(a, b) | Expr::Imp(a, b) | Expr::Or(a, b) => pending.extend([&**a, &**b]),
                Expr::Forall(_, body) => pending.push(body),
                Expr::False => (),
            }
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
        let rigids = self.theory.env.rigids().iter().cloned().collect();
        let assumptions = self
            .locals
            .iter()
            .map(|(name, sort)| format!("{name}: {sort}"))
            .chain(
                self.proofs
                    .iter()
                    .map(|(name, fact)| format!("{name}: {}", fact.display_in(&rigids))),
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
