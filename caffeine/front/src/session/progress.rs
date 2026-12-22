use super::CloseCase;

const GUARD_ARMS: [&str; 2] = ["if", "else"];

pub(super) fn guard_arm(name: &str) -> Option<usize> {
    GUARD_ARMS.iter().position(|arm| *arm == name)
}

pub(super) enum Progress {
    Pending,
    SameArm(usize),
    Branches,
}

pub(super) fn opened_arms(cases: &[CloseCase], arm: Option<&str>, check: Option<usize>) -> bool {
    arm.is_none()
        && check.is_some()
        && cases
            .iter()
            .map(|case| case.goal.case.as_deref())
            .eq(GUARD_ARMS.map(Some))
}

pub(super) fn after(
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
        opened_arms(cases, arm, check).then_some(Progress::Branches)
    }
}
