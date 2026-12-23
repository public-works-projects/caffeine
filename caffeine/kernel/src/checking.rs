//! Schedule proof components and share the checked prefix across entry points.
mod parameters;
mod schedule;

use crate::syntax::{Decl, Pos};
use crate::{CheckFailure, CheckResult, CloseCase, Report, Result, Theory, groups, replay};
use schedule::{Unit, schedule};

/// Check all declarations or the prefix ending with the selected spec
/// and its proof dependencies. The caller still parses the entire document.
pub fn check(declarations: &[Decl], selected: Option<&str>) -> Result<Vec<Report>> {
    check_detailed(declarations, selected).map_err(CheckFailure::into_error)
}

/// Check the same prefix as [`check`], with structured failure information.
pub fn check_detailed(declarations: &[Decl], selected: Option<&str>) -> CheckResult<Vec<Report>> {
    let (mut theory, declarations) = start(declarations)?;
    let mut reports = vec![];
    for unit in schedule(declarations) {
        let target = selected.and_then(|name| unit.find(name));
        let results = admit(&mut theory, unit)?;
        if let Some(target) = target {
            return results
                .into_iter()
                .find(|report| report.name == target.name)
                .map(|report| vec![report])
                .ok_or_else(|| {
                    target
                        .pos
                        .error(format!("'{}' has no checked spec proof", target.name))
                        .into()
                });
        }
        reports.extend(results);
    }
    if let Some(name) = selected {
        return Err(unknown(name).into());
    }
    if reports.is_empty() && !theory.facts.values().any(|fact| fact.premises.is_none()) {
        return Err(Pos { line: 1, column: 1 }
            .error("no spec proofs to check")
            .into());
    }
    Ok(reports)
}

/// Validate a declaration-only document for editor analysis. The caller
/// omits proof bodies. Even a document with no specs may contain definitions.
/// No proof report or usable theory is returned by this operation.
pub fn validate_statements(declarations: &[Decl]) -> Result<()> {
    let (mut theory, declarations) = start(declarations).map_err(CheckFailure::into_error)?;
    for group in crate::declaration_groups(declarations) {
        if let crate::syntax::DeclKind::Theorem { proof, .. } = &group[0].kind
            && !matches!(proof.kind, crate::syntax::ProofKind::Todo)
        {
            return Err(proof
                .pos
                .error("statement validation expects omitted proofs"));
        }
        admit(&mut theory, Unit::Ordinary(group)).map_err(CheckFailure::into_error)?;
    }
    Ok(())
}

/// Inspect typed target cases. Cases inside an unfinished recursive proof
/// component remain open, even when their own local refutations succeed.
pub fn close_cases(declarations: &[Decl], selected: &str) -> Result<Vec<CloseCase>> {
    with_target(declarations, selected, |theory, target, unit| match unit {
        Unit::Ordinary(_) => replay::collect_cases(theory, target),
        Unit::Recursive(members) => groups::inspect(theory, &members, target),
    })
}

/// Replay to one immutable program point. This returns observations only.
pub fn proof_scope(
    declarations: &[Decl],
    selected: &str,
    point: crate::ProgramPoint<'_>,
) -> Result<crate::ProofScope> {
    with_target(declarations, selected, |theory, target, unit| {
        let group = match &unit {
            Unit::Ordinary(_) => None,
            Unit::Recursive(members) => Some(groups::Group::new(theory, members, false)?),
        };
        replay::scope_at(theory, target, group.as_ref(), point)
    })
}

/// Inspect typed call comparisons for the target's recursive component.
/// These observations may guide the choice of a certificate.
pub fn termination_rows(declarations: &[Decl], selected: &str) -> Result<Vec<groups::CallRow>> {
    with_target(declarations, selected, |theory, target, unit| match unit {
        Unit::Ordinary(_) => groups::rows(theory, &[target]),
        Unit::Recursive(members) => groups::rows(theory, &members),
    })
}

fn with_target<T>(
    declarations: &[Decl],
    selected: &str,
    collect: impl FnOnce(&Theory, &Decl, Unit<'_>) -> Result<T>,
) -> Result<T> {
    let (mut theory, declarations) = start(declarations).map_err(CheckFailure::into_error)?;
    for unit in schedule(declarations) {
        if let Some(target) = unit.find(selected) {
            theory.open_parameters(&unit)?;
            if theory.known(&target.name) {
                return Err(target
                    .pos
                    .error(format!("duplicate declaration '{}'", target.name)));
            }
            return collect(&theory, target, unit).map_err(|e| {
                CheckFailure::from(e)
                    .in_declaration(&target.name)
                    .into_error()
            });
        }
        admit(&mut theory, unit).map_err(CheckFailure::into_error)?;
    }
    Err(unknown(selected))
}

fn admit(theory: &mut Theory, unit: Unit<'_>) -> CheckResult<Vec<Report>> {
    theory.open_parameters(&unit)?;
    let result = admit_open(theory, unit);
    theory.env.set_rigids(&[]);
    result
}

fn admit_open(theory: &mut Theory, unit: Unit<'_>) -> CheckResult<Vec<Report>> {
    match unit {
        Unit::Ordinary(decls) => theory
            .declare_group(decls)
            .map(|report| report.into_iter().collect())
            .map_err(|e| e.in_declaration(&decls[0].name)),
        Unit::Recursive(members) => {
            let checked = groups::check(theory, &members).map_err(|mut failure| {
                if let CheckFailure::Rejected(error) = &mut failure {
                    let names = members.iter().map(|d| d.name.as_str()).collect::<Vec<_>>().join(", ");
                    error.message = format!("Proof cycle ({names}): recursive uses within this group are allowed only on something smaller. {}", error.message);
                }
                failure
            })?;
            Ok(members
                .into_iter()
                .zip(checked)
                .map(|(decl, proof)| theory.remember_checked(decl, proof))
                .collect())
        }
    }
}

fn unknown(name: &str) -> crate::syntax::Error {
    Pos { line: 1, column: 1 }.error(format!("unknown spec '{name}'"))
}

// R-ORDER-01. The ordinary declarations are checked in the empty theory.
// Neither their own proofs nor a hand-written lookalike can trigger links.
fn start(declarations: &[Decl]) -> CheckResult<(Theory, &[Decl])> {
    let mut theory = Theory::default();
    let Some((bundle, rest)) = crate::syntax::ordering::split(declarations) else {
        return Ok((theory, declarations));
    };
    for unit in schedule(bundle) {
        admit(&mut theory, unit)?;
    }
    theory.ordering = true;
    Ok((theory, rest))
}
