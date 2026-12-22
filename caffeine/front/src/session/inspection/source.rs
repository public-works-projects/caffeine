//! Relate positions in tentative inserts to the submitted source.
#[derive(Clone, Copy)]
pub(super) struct Insertion {
    at: usize,
    bytes: usize,
}

impl Insertion {
    pub(super) fn read(before: &str, after: &str, at: usize) -> Option<Self> {
        let bytes = after.len().checked_sub(before.len())?;
        let moved = at.checked_add(bytes)?;
        (bytes != 0
            && before.get(..at)? == after.get(..at)?
            && before.get(at..)? == after.get(moved..)?)
        .then_some(Self { at, bytes })
    }

    pub(super) fn forward(self, offset: usize) -> usize {
        if offset < self.at {
            offset
        } else {
            offset + self.bytes
        }
    }

    pub(super) fn original(self, offset: usize) -> Option<usize> {
        if offset < self.at {
            Some(offset)
        } else {
            offset
                .checked_sub(self.bytes)
                .filter(|before| *before >= self.at)
        }
    }
}

pub(super) fn original(history: &[Insertion], offset: usize) -> Option<usize> {
    history
        .iter()
        .rev()
        .try_fold(offset, |offset, edit| edit.original(offset))
}
