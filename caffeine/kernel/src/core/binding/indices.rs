//! [deBruijn1972] §3, pp. 383–384, describes references by binder distance
//! starting at one. Core starts at zero and counts only enclosing binders
//! at a bound occurrence. Locals retain their names.

/// Insert `amount` surrounding binders outside `cutoff` inner binders.
/// At or above `cutoff`, `index + amount` must fit in `usize`.
pub(super) fn shift_index(index: usize, cutoff: usize, amount: usize) -> Option<usize> {
    if index < cutoff {
        None
    } else {
        Some(index + amount)
    }
}

pub(super) enum Opening {
    Keep,
    Replace,
    Reindex(usize),
}

/// Remove the binder just outside `cutoff` inner binders.
pub(super) fn open_index(index: usize, cutoff: usize) -> Opening {
    if index < cutoff {
        Opening::Keep
    } else if index == cutoff {
        Opening::Replace
    } else {
        Opening::Reindex(index - 1)
    }
}
