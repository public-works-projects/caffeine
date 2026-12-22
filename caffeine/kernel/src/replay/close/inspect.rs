use super::notes::Notes;
use super::{Context, Outcome};
use crate::core::Term;
use crate::replay::{Prepared, prepare};
use crate::syntax::{Decl, DeclKind, Proof};
use crate::{CloseCase, Result, Theory};
use std::collections::BTreeMap;

pub(crate) fn collect_cases(theory: &Theory, decl: &Decl) -> Result<Vec<CloseCase>> {
    let DeclKind::Theorem {
        params,
        requires,
        goal,
        proof,
    } = &decl.kind
    else {
        return Err(decl.pos.error(format!("'{}' is not a theorem", decl.name)));
    };
    let Prepared {
        cx, goal, mut log, ..
    } = prepare(theory, decl, params, requires, goal)?;
    // Global facts are a separate export budget. Their display does not decide
    // whether any case is checked. A failed unfolding keeps the original fact.
    let globals = theory
        .facts
        .iter()
        .map(|(name, fact)| {
            let reduced = theory
                .env
                .unfolder()
                .reduce(&fact.statement, |_| {})
                .unwrap_or_else(|_| fact.statement.clone());
            (name.clone(), reduced)
        })
        .collect();
    let mut cases = Vec::new();
    cx.visit_cases(proof, &goal, &mut log, |cx, case, proof, goal, _| {
        cases.push(cx.inspect_close(&decl.name, case, proof, goal, &globals)?);
        Ok(())
    })?;
    Ok(cases)
}

impl Context<'_> {
    fn inspect_close(
        &self,
        theorem: &str,
        case: Option<&str>,
        proof: &Proof,
        goal: &Term,
        globals: &BTreeMap<String, Term>,
    ) -> Result<CloseCase> {
        let mut notes = Notes::default();
        let reserved = self.reserved_names(theorem);
        let (base, outcome) = self.evaluate_close(proof, goal, |detail| {
            notes.observe(detail, &reserved);
        })?;
        let exported = self.export(theorem, case, goal, globals, |label, term| match &base {
            Some(base) => {
                label.map_or_else(|| base.goal.clone(), |name| base.hypotheses[name].clone())
            }
            None => term.clone(),
        });
        let open = match outcome {
            Outcome::Checked(_) => None,
            Outcome::Open(open) => Some(open.message),
        };
        let omitted = base
            .as_ref()
            .map_or_else(Vec::new, |base| base.omitted_notes(&reserved));
        let (steps, effects) = notes.finish();
        Ok(CloseCase {
            goal: exported,
            open,
            steps,
            effects,
            omitted,
        })
    }
}
