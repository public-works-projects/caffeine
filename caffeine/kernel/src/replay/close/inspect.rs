use super::notes::Notes;
use super::{Context, Evidence, Outcome};
use crate::core::Term;
use crate::groups::Group;
use crate::replay::{Prepared, prepare, prepare_group};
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
    collect_prepared(prepare(theory, decl, params, requires, goal)?, decl, proof)
}

pub(crate) fn collect_group_cases(
    theory: &Theory,
    decl: &Decl,
    group: &Group<'_>,
) -> Result<Vec<CloseCase>> {
    let (prepared, proof) = prepare_group(theory, decl, group)?;
    collect_prepared(prepared, decl, proof)
}

fn collect_prepared(prepared: Prepared<'_>, decl: &Decl, proof: &Proof) -> Result<Vec<CloseCase>> {
    let Prepared {
        cx, goal, mut log, ..
    } = prepared;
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
        let mut labels = Vec::new();
        let outcome = self.evaluate_close(proof, goal, |evidence| match evidence {
            Evidence::Arithmetic(step, term, _) => {
                labels.push(step.name.clone());
                notes.arithmetic(step, term, &reserved);
            }
            Evidence::Application(item, instance, scope) => {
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
            }
        })?;
        let mut exported = self.export(theorem, case, goal, locals, instances);
        exported.reserved.extend(labels);
        let open = match outcome {
            Outcome::Checked(_) => None,
            Outcome::Open(open) => Some(open.message),
        };
        let omitted = self.omitted_notes(&exported.reserved);
        Ok(CloseCase {
            goal: exported,
            needs_search: open.is_some(),
            open,
            steps: Vec::new(),
            effects: notes.finish(),
            omitted,
        })
    }
}
