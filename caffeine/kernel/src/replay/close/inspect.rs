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
        return Err(decl
            .pos
            .error(format!("'{}' has no spec proof to inspect", decl.name)));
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
        proof: super::Leaf<'_>,
        goal: &Term,
    ) -> Result<CloseCase> {
        let mut notes = Notes::default();
        let mut inherited = proof
            .start
            .as_ref()
            .filter(|_| case.is_some())
            .map_or(0, |s| s.claims());
        let reserved = self.reserved_names(theorem);
        let mut locals = self.locals.clone();
        let mut instances = Vec::new();
        let mut labels = Vec::new();
        let mut established = Vec::new();
        let outcome = self.evaluate_close(proof, goal, |evidence| match evidence {
            Evidence::Statement(index, term) => {
                let kind = if inherited > 0 {
                    inherited -= 1;
                    "prefix"
                } else {
                    "check"
                };
                established.push((format!("${kind}.{index}"), term.to_expr(&reserved)));
                notes.statement(term, &reserved);
            }
            Evidence::Arithmetic(step, term, private) => {
                if !private {
                    established.push((step.name.clone(), term.to_expr(&reserved)));
                }
                labels.push(step.name.clone());
                notes.arithmetic(step, term, private, &reserved);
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
        let (check, target) = target(&outcome, goal)?;
        let mut exported = self.export(theorem, case, target, locals, instances);
        if let Outcome::Open(super::Open {
            decrease: Some((_, _, text)),
            ..
        }) = &outcome
        {
            exported.original = self.pretty_sequent(text);
        }
        exported.check = check;
        exported.hypotheses.extend(established);
        self.export_applied_ranks(&mut exported);
        exported.reserved.extend(labels);
        let (open, decrease, interrupted_at) = match outcome {
            Outcome::Checked(_) => (None, None, None),
            Outcome::Open(open) => (
                Some(open.message),
                open.decrease.map(|(pos, _, text)| (pos, text)),
                open.interrupted_at,
            ),
        };
        let omitted = self.omitted_notes(&exported.reserved);
        Ok(CloseCase {
            goal: exported,
            decrease,
            interrupted_at,
            needs_search: open.is_some(),
            open,
            steps: Vec::new(),
            effects: notes.finish(),
            omitted,
        })
    }
}

// Never substitute the result for a pending check that failed to lower.
// An interrupted path is display-only and has no editable slot.
fn target<'a>(outcome: &'a Outcome, goal: &'a Term) -> Result<(Option<usize>, &'a Term)> {
    Ok(match outcome {
        Outcome::Open(super::Open {
            checkpoint: Some((index, pos, term)),
            message,
            ..
        }) => {
            let target = term.as_ref().ok_or_else(|| {
                pos.error(format!("Cannot inspect the pending statement. {message}"))
            })?;
            (Some(*index), target)
        }
        Outcome::Open(super::Open {
            decrease: Some((_, term, _)),
            ..
        }) => (None, term),
        _ => (None, goal),
    })
}
