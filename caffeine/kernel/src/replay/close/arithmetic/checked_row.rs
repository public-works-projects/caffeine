#[derive(Clone)]
pub(super) enum CheckedRow<T> {
    Ordinary(T),
    Private(T),
    Suspended(T),
    Retired,
}

pub(super) fn depends_on_goal<T>(row: Option<&CheckedRow<T>>) -> bool {
    matches!(row, Some(CheckedRow::Private(_)))
}

pub(super) fn retire<T>(row: &mut CheckedRow<T>) {
    *row = CheckedRow::Retired;
}

pub(super) enum Lookup<'a, T> {
    Visible(&'a T, bool),
    Hidden,
    Missing,
}

// Hidden rows still reserve the name and block fallback to a premise.
pub(super) fn lookup<T>(row: Option<&CheckedRow<T>>) -> Lookup<'_, T> {
    match row {
        Some(CheckedRow::Ordinary(term)) => Lookup::Visible(term, false),
        Some(CheckedRow::Private(term)) => Lookup::Visible(term, true),
        Some(CheckedRow::Suspended(_) | CheckedRow::Retired) => Lookup::Hidden,
        None => Lookup::Missing,
    }
}
