pub(in crate::groups) enum Residual<T> {
    Solved,
    Failed,
    Claim(T),
}

pub(super) enum Bound {
    CallerFloor,
    Strict,
    Weak,
}

pub(super) enum Recipe<T> {
    Check(Bound),
    Both(Bound, Bound),
    Either {
        direct: (Bound, Bound),
        keep: Bound,
        suffix: T,
    },
}

// D = strict OR (weak AND suffix). Strict includes the caller floor.
pub(super) fn prepend<T>(suffix: Residual<T>) -> Recipe<T> {
    match suffix {
        Residual::Solved => Recipe::Check(Bound::Weak),
        Residual::Failed => Recipe::Both(Bound::CallerFloor, Bound::Strict),
        Residual::Claim(suffix) => Recipe::Either {
            direct: (Bound::CallerFloor, Bound::Strict),
            keep: Bound::Weak,
            suffix,
        },
    }
}
