use super::notes::Notes;
use super::{Context, Outcome};
use crate::core::Term;
use crate::replay::{Prepared, prepare};
use crate::syntax::{Decl, DeclKind, Proof};
use crate::{CloseCase, Result, Theory};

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
    let mut cases = Vec::new();
    cx.visit_cases(proof, &goal, &mut log, |cx, case, proof, goal, _| {
        cases.push(cx.inspect_close(&decl.name, case, proof, goal)?);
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
    ) -> Result<CloseCase> {
        let mut notes = Notes::default();
        let reserved = self.reserved_names(theorem);
        let mut locals = self.locals.clone();
        let mut instances = Vec::new();
        let outcome = self.evaluate_close(proof, goal, |item, instance, scope| {
            for witness in &item.witnesses {
                locals.insert(witness.clone(), scope[witness].clone());
            }
            let facts = instance
                .facts
                .iter()
                .map(|fact| fact.to_expr(&reserved))
                .collect();
            instances.push((item.pos, item.name.clone(), facts));
            notes.observe(item, instance, scope, &reserved);
        })?;
        let exported = self.export(theorem, case, goal, locals, instances);
        let open = match outcome {
            Outcome::Checked(_) => None,
            Outcome::Open(open) => Some(open.message),
        };
        let omitted = self.omitted_notes(&exported.reserved);
        Ok(CloseCase {
            goal: exported,
            open,
            steps: Vec::new(),
            effects: notes.finish(),
            omitted,
        })
    }
}
