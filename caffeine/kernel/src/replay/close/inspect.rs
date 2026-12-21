use super::{Context, Outcome};
use crate::core::Term;
use crate::replay::prepare;
use crate::syntax::{Decl, DeclKind, Proof, ProofKind};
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
    let (context, goal, mut log) = prepare(theory, decl, params, requires, goal)?;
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
    if matches!(proof.kind, ProofKind::Induction { .. }) {
        context.induction_cases(proof, &goal, &mut log, |cx, case, goal, _| {
            cases.push(cx.inspect_close(
                &decl.name,
                Some(&case.constructor),
                &case.proof,
                goal,
                &globals,
            )?);
            Ok(())
        })?;
    } else {
        cases.push(context.inspect_close(&decl.name, None, proof, &goal, &globals)?);
    }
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
        let mut steps = Trace::default();
        let (base, outcome) =
            self.evaluate_close(proof, goal, |label, term| steps.push(label, term))?;
        let exported = self.export(theorem, case, proof, goal, globals, |label, term| {
            Ok(match &base {
                Some(base) => {
                    label.map_or_else(|| base.goal.clone(), |name| base.hypotheses[name].clone())
                }
                None => term.clone(),
            })
        })?;
        let open = match outcome {
            Outcome::Checked(_) => None,
            Outcome::Open(reason) => Some(reason),
        };
        Ok(CloseCase {
            goal: exported,
            open,
            steps: steps.entries,
        })
    }
}

#[derive(Default)]
struct Trace {
    entries: Vec<String>,
    bytes: usize,
}

impl Trace {
    fn push(&mut self, label: &str, term: &Term) {
        const MAX_BYTES: usize = 4 * 1024 * 1024;
        if self.bytes >= MAX_BYTES {
            return;
        }
        let entry = format!("{label}: {term}");
        self.bytes += entry.len();
        if self.bytes > MAX_BYTES {
            self.entries
                .push("unfolding trace display limit reached".into());
        } else {
            self.entries.push(entry);
        }
    }
}
