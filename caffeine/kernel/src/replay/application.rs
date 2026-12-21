//! Synthesis of a proof application's type from its head and supplied arguments.
use super::{Context, Evidence, unresolved_auto};
use crate::core::Term;
use crate::syntax::{Expr, Proof, ProofKind};
use crate::{Names, Result};

impl Context<'_> {
    pub(super) fn infer(&self, p: &Proof, log: &mut Vec<String>) -> Result<Evidence> {
        if matches!(p.kind, ProofKind::Auto { .. }) {
            return Err(unresolved_auto(p.pos));
        }
        let ProofKind::Apply(name, groups) = &p.kind else {
            return Err(p.pos.error(
                "this proof needs an expected goal; use it in an exact step or as an argument",
            ));
        };
        let mut evidence = if let Some(local) = self.proofs.get(name) {
            local.clone()
        } else if let Some(fact) = self.theory.facts.get(name) {
            Evidence {
                formula: fact.statement.clone(),
                used: Names::from([name.clone()]),
            }
        } else {
            return Err(p.pos.error(format!("unknown proof '{name}' (only earlier declarations and local hypotheses are available)")));
        };
        for group in groups {
            if group.is_empty() {
                return Err(p.pos.error(format!("empty argument group on '{name}'")));
            }
            for arg in group {
                evidence.formula =
                    self.apply_argument(name, &evidence.formula, arg, &mut evidence.used, log)?;
            }
        }
        Ok(evidence)
    }

    fn apply_argument(
        &self,
        name: &str,
        f: &Term,
        arg: &Proof,
        dependencies: &mut Names,
        log: &mut Vec<String>,
    ) -> Result<Term> {
        let pos = arg.pos;
        // Preserve named premises in diagnostics. Unfold only if the
        // connective is hidden behind a checked definition.
        let expanded;
        let head = if f.as_forall().is_some() || f.as_imp().is_some() {
            f
        } else {
            expanded = self.norm(f, pos)?;
            &expanded
        };
        Ok(if let Some(sort) = head.as_forall() {
            let value = self.theory.env.lower(&as_expr(arg)?, &self.locals, pos)?;
            if value.sort() != sort {
                return Err(pos.error(format!(
                    "'{name}' expects sort {sort}, found {} for {value}",
                    value.sort()
                )));
            }
            head.instantiate(&value)
        } else if let Some((premise, conclusion)) = head.as_imp() {
            let used = self.prove(arg, premise, log).map_err(|mut e| {
                e.message = format!("applying '{name}' requires {premise}\n  {}", e.message);
                e
            })?;
            dependencies.extend(used);
            conclusion.clone()
        } else {
            return Err(pos.error(format!("'{name}' has no further arguments at {f}")));
        })
    }
}

// A proof application can carry both term and deduction arguments. Only
// first-order names and function applications inhabit a term position.
fn as_expr(p: &Proof) -> Result<Expr> {
    if matches!(p.kind, ProofKind::Auto { .. }) {
        return Err(unresolved_auto(p.pos));
    }
    if let ProofKind::Apply(name, groups) = &p.kind {
        match groups.as_slice() {
            [] => return Ok(Expr::Name(name.clone())),
            [args] => {
                return Ok(Expr::App(
                    name.clone(),
                    args.iter().map(as_expr).collect::<Result<_>>()?,
                ));
            }
            _ => {}
        }
    }
    Err(p.pos.error("expected a first-order term"))
}
