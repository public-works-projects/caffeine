//! Open goals for untrusted discovery. The same typed contexts drive replay.
use super::{Context, prepare};
use crate::core::Term;
use crate::syntax::{Decl, DeclKind, Proof, ProofKind};
use crate::{Names, Obligation, Result, Theory};
use std::collections::BTreeMap;

pub(crate) fn collect(theory: &Theory, decl: &Decl) -> Result<Vec<Obligation>> {
    let DeclKind::Theorem {
        params,
        requires,
        goal,
        proof,
    } = &decl.kind
    else {
        return Err(decl.pos.error(format!("'{}' is not a theorem", decl.name)));
    };
    let (cx, goal, mut log) = prepare(theory, decl, params, requires, goal)?;
    // Only facts admitted by strict prefix replay are visible.
    let globals = theory
        .facts
        .iter()
        .map(|(name, fact)| Ok((name.clone(), theory.env.norm(&fact.statement, decl.pos)?)))
        .collect::<Result<BTreeMap<_, _>>>()?;
    let mut result = Vec::new();
    if matches!(proof.kind, ProofKind::Induction { .. }) {
        cx.induction_cases(proof, &goal, &mut log, |case_cx, case, goal, _| {
            result.push(case_cx.export(
                &decl.name,
                Some(&case.constructor),
                &case.proof,
                goal,
                &globals,
            )?);
            Ok(())
        })?;
    } else {
        result.push(cx.export(&decl.name, None, proof, &goal, &globals)?);
    }
    Ok(result)
}

impl Context<'_> {
    fn export(
        &self,
        theorem: &str,
        case: Option<&str>,
        proof: &Proof,
        goal: &Term,
        globals: &BTreeMap<String, Term>,
    ) -> Result<Obligation> {
        let reserved = self.reserved_names(theorem);
        let pos = proof.pos;
        let hypotheses = self
            .proofs
            .iter()
            .map(|(name, fact)| {
                Ok((
                    name.clone(),
                    self.norm(&fact.formula, pos)?.to_expr(&reserved),
                ))
            })
            .collect::<Result<BTreeMap<_, _>>>()?;
        let goal_expr = self.norm(goal, pos)?.to_expr(&reserved);
        let original = self.pretty_sequent(goal);
        Ok(Obligation {
            theorem: theorem.into(),
            case: case.map(String::from),
            auto: matches!(proof.kind, ProofKind::Auto { .. }),
            locals: self.locals.clone(),
            globals: globals
                .iter()
                .map(|(name, term)| (name.clone(), term.to_expr(&reserved)))
                .collect(),
            hypotheses,
            goal: goal_expr,
            original,
            signatures: self.theory.env.signatures(),
            reserved,
        })
    }

    fn reserved_names(&self, theorem: &str) -> Names {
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
                    .map(|(name, fact)| format!("{name}: {}", fact.formula)),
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
