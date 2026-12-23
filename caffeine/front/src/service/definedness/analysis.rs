//! R-WD-01 advice over type-validated, unsimplified source statements.
//! A pass is sufficient for the partial interpretation. The Boolean search
//! and witness choices are incomplete, so a warning only reports a possible
//! gap in the guards. Definition dispatch needs a known constructor or an
//! unrestricted equation. Recursive calls and missing equations are opaque
//! with unknown domain, even though the proof language uses total terms.
mod definitions;
mod evaluate;
mod logic;
mod numbers;

use super::Finding;
use caffeine_kernel::syntax::{Decl, DeclKind, Expr, Param, Pos};
use definitions::{Catalog, spend};
use evaluate::Evaluator;

const DOCUMENT_VISITS: usize = 100_000;
const FINDINGS: usize = 256;
const ROOT_VISITS: usize = 8_192;

/// The source service validates ranks and declaration scopes before calling.
pub(super) fn analyze(decls: &[Decl]) -> Vec<Finding> {
    let mut budget = DOCUMENT_VISITS;
    let Ok(catalog) = Catalog::new(decls, &mut budget) else {
        return vec![incomplete(
            "<document>",
            Pos::default(),
            "definition index limit",
            vec![],
        )];
    };
    let mut findings = Vec::new();
    for decl in decls {
        let spent = spend(&mut budget, 1);
        if spent.is_err() || findings.len() == FINDINGS {
            findings.push(incomplete(
                &decl.name,
                decl.pos,
                "document advice limit",
                vec![],
            ));
            break;
        }
        match &decl.kind {
            DeclKind::Axiom(params, body) => {
                theorem(
                    &catalog,
                    decl,
                    params,
                    &[],
                    body,
                    &mut budget,
                    &mut findings,
                );
            }
            DeclKind::Theorem {
                params,
                requires,
                goal,
                ..
            } => {
                theorem(
                    &catalog,
                    decl,
                    params,
                    requires,
                    goal,
                    &mut budget,
                    &mut findings,
                );
            }
            DeclKind::Def(_, _, equations) => {
                for eq in equations {
                    if spend(&mut budget, 1).is_err() || findings.len() == FINDINGS {
                        findings.push(incomplete(
                            &decl.name,
                            eq.pos,
                            "document advice limit",
                            vec![],
                        ));
                        return findings;
                    }
                    let formal_names = || catalog.formals(&eq.lhs);
                    check(
                        &catalog,
                        (&decl.name, eq.pos),
                        &[],
                        &eq.rhs,
                        formal_names,
                        &mut budget,
                        &mut findings,
                    );
                }
            }
            _ => (),
        }
    }
    findings
}

fn theorem<'a>(
    catalog: &'a Catalog<'a>,
    decl: &Decl,
    params: &'a [Param],
    requires: &'a [(String, Expr)],
    formula: &'a Expr,
    budget: &mut usize,
    findings: &mut Vec<Finding>,
) {
    check(
        catalog,
        (&decl.name, decl.pos),
        requires,
        formula,
        || params.iter().map(|p| p.name.as_str()),
        budget,
        findings,
    );
}

fn check<'a, I: IntoIterator<Item = &'a str>>(
    catalog: &'a Catalog<'a>,
    (name, pos): (&str, Pos),
    premises: &'a [(String, Expr)],
    goal: &'a Expr,
    names: impl FnOnce() -> I,
    budget: &mut usize,
    findings: &mut Vec<Finding>,
) {
    match relevant(catalog, premises, goal, budget) {
        Ok(false) => return,
        Err(()) => {
            findings.push(incomplete(name, pos, "source inspection limit", vec![]));
            return;
        }
        Ok(true) => (),
    }
    let mut evaluator = Evaluator::new(catalog);
    let checked = evaluator.scope(names()).and_then(|scope| {
        let value = evaluator.statement(premises, goal, &scope)?;
        Ok((evaluator.checked(&value)?, evaluator.guarded(&value), value))
    });
    let dependencies = evaluator.origins();
    let (status, reason) = match checked {
        Ok((true, true, value)) => (
            "guarded",
            value.guard_note.unwrap_or_else(|| {
                "The demanded divisors are nonzero by a constant or an exact local guard.".into()
            }),
        ),
        Ok((true, false, value)) => (
            "decisive",
            value.decisive_note.unwrap_or_else(|| {
                "The symmetric definedness condition holds for every parameter assignment.".into()
            }),
        ),
        Ok((false, _, _)) if evaluator.unresolved => {
            findings.push(incomplete(
                name,
                pos,
                "a definition could not be resolved",
                dependencies,
            ));
            return;
        }
        Ok((false, _, _)) => (
            "warning",
            "The analysis could not establish symmetric definedness. A divisor may be zero.".into(),
        ),
        Err(()) => {
            findings.push(incomplete(
                name,
                pos,
                "definedness work limit",
                dependencies,
            ));
            return;
        }
    };
    findings.push(Finding {
        name: name.into(),
        pos,
        status,
        reason,
        dependencies,
    });
}

fn relevant(
    catalog: &Catalog<'_>,
    premises: &[(String, Expr)],
    goal: &Expr,
    document: &mut usize,
) -> Result<bool, ()> {
    let allowed = ROOT_VISITS.min(*document);
    let mut remaining = allowed;
    let result = (|| {
        let mut found = catalog.relevant(goal, &mut remaining)?;
        for (_, premise) in premises {
            found |= catalog.relevant(premise, &mut remaining)?;
        }
        Ok(found)
    })();
    *document -= allowed - remaining;
    result
}

fn incomplete(name: &str, pos: Pos, reason: &str, dependencies: Vec<Pos>) -> Finding {
    Finding {
        name: name.into(),
        pos,
        status: "not-checked",
        reason: format!("Definedness was not checked because of {reason}."),
        dependencies,
    }
}

#[cfg(test)]
mod tests;
