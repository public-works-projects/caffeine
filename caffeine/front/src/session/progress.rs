use super::{CloseCase, Document};
use caffeine_kernel::syntax::{DeclKind, ProofKind};

pub(super) enum Progress {
    Pending,
    SameArm(usize),
    Branches,
}

pub(super) fn opened_arms(
    doc: &Document,
    theorem: &str,
    cases: &[CloseCase],
    arm: Option<&str>,
    check: Option<usize>,
) -> bool {
    if arm.is_some() || check.is_none() || cases.is_empty() {
        return false;
    }
    let Some(decl) = doc.decls.iter().find(|decl| decl.name == theorem) else {
        return false;
    };
    let DeclKind::Theorem { proof, .. } = &decl.kind else {
        return false;
    };
    let ProofKind::Guarded { test, arms, .. } = &proof.body().kind else {
        return false;
    };
    arms.len() == cases.len()
        && cases.iter().enumerate().all(|(index, case)| {
            test.arm_name(index)
                .is_some_and(|name| case.goal.case.as_ref() == Some(&name))
        })
}

pub(super) fn after(
    doc: &Document,
    theorem: &str,
    cases: &[CloseCase],
    arm: Option<&str>,
    check: Option<usize>,
) -> Option<Progress> {
    if let Some(index) = cases
        .iter()
        .position(|case| case.goal.case.as_deref() == arm)
    {
        let next = &cases[index];
        let advanced = match check {
            Some(check) => next.goal.check.is_none_or(|next| next > check),
            None => next.goal.check.is_none() && !next.needs_search,
        };
        Some(if advanced {
            Progress::SameArm(index)
        } else {
            Progress::Pending
        })
    } else {
        // Arm-local check ordinals start at zero. They cannot be compared
        // with the checkpoint that was just discharged in the shared prefix.
        opened_arms(doc, theorem, cases, arm, check).then_some(Progress::Branches)
    }
}
