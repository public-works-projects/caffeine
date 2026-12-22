use crate::syntax::{Decl, DeclKind};

/// A run of datatypes shares one admission. Other declarations keep their
/// own place in the chronological prefix.
pub(crate) fn declaration_groups(mut declarations: &[Decl]) -> impl Iterator<Item = &[Decl]> {
    std::iter::from_fn(move || {
        let first = declarations.first()?;
        let count = if matches!(first.kind, DeclKind::Data(_)) {
            declarations
                .iter()
                .take_while(|decl| matches!(decl.kind, DeclKind::Data(_)))
                .count()
        } else {
            1
        };
        let (group, remaining) = declarations.split_at(count);
        declarations = remaining;
        Some(group)
    })
}
