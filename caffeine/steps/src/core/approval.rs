//! What the judge hands out for each thing it accepts. A row that is not a
//! supposition, a part of a row or a display of one cannot be recorded
//! without it, and only the judge can make it.

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Approval(());

impl Approval {
    pub(super) fn grant() -> Option<Self> {
        Some(Self(()))
    }
}
