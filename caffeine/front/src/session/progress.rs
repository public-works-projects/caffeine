use super::{CloseCase, Document};
use caffeine_kernel::syntax::{DeclKind, Pos, ProofKind, ProofLine};

pub(super) enum Progress {
    Pending,
    SameArm(usize),
    Branches,
    CompletedSplit,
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
    source: &str,
    insertion: std::ops::Range<usize>,
) -> Option<Progress> {
    // Generated decreases are statement checks too. Compare against the
    // authored checkpoint's new ordinal, never an inserted prerequisite.
    let check = check.map(|index| {
        index
            + doc
                .slots
                .iter()
                .filter(|slot| {
                    slot.theorem == theorem
                        && slot.case.as_deref() == arm
                        && slot.check.is_some()
                        && insertion.contains(&slot.body_start)
                })
                .count()
    });
    if let Some(index) = cases
        .iter()
        .position(|case| case.goal.case.as_deref() == arm)
    {
        let next = &cases[index];
        if let Some((pos, _)) = &next.decrease
            && crate::parser::token_range(source, *pos)
                .is_none_or(|token| token.start < insertion.end)
        {
            return Some(Progress::Pending);
        }
        let advanced = match check {
            Some(check) => next.goal.check.is_none_or(|next| next > check),
            None => next.goal.check.is_none() && !next.needs_search,
        };
        Some(if advanced {
            Progress::SameArm(index)
        } else {
            Progress::Pending
        })
    } else if arm.is_none() && check.is_none() && completed_split(cases) {
        Some(Progress::CompletedSplit)
    } else {
        // Arm-local check ordinals start at zero. They cannot be compared
        // with the checkpoint that was just discharged in the shared prefix.
        opened_arms(doc, theorem, cases, arm, check).then_some(Progress::Branches)
    }
}

// Preserve the meaning of authored @goal references, even those with
// coefficient zero. An arm-local check suspends any private prefix rows,
// so only the same linear block since its previous check is relevant.
pub(super) fn preserves_target(doc: &Document, theorem: &str, at: Pos) -> bool {
    let Some(decl) = doc.decls.iter().find(|d| d.name == theorem) else {
        return false;
    };
    let DeclKind::Theorem { proof, .. } = &decl.kind else {
        return false;
    };
    let mut safe = false;
    proof.visit_lines(|lines, _| {
        let mut private = false;
        for line in lines {
            match line {
                ProofLine::Check { .. } => private = false,
                ProofLine::Arithmetic(step) => private |= step.references_goal(),
                ProofLine::Use(item) if item.pos == at => {
                    safe = !private;
                    break;
                }
                ProofLine::Use(_) => {}
            }
        }
    });
    safe
}

// A direct final slot can become a conditional. Both children must
// discharge the original result, including any omitted negative arm.
pub(super) fn completed_split(cases: &[CloseCase]) -> bool {
    cases.len() == 2
        && cases.iter().zip(["if", "else"]).all(|(case, name)| {
            case.goal.case.as_deref() == Some(name)
                && case.goal.check.is_none()
                && case.interrupted_at.is_none()
                && case.decrease.is_none()
                && !case.needs_search
        })
}
