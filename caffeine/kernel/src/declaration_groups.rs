use crate::syntax::{Decl, DeclKind};

/// A consecutive run of datatypes or definitions shares one admission.
pub(crate) fn declaration_groups(mut declarations: &[Decl]) -> impl Iterator<Item = &[Decl]> {
    std::iter::from_fn(move || {
        let first = declarations.first()?;
        let count = if matches!(first.kind, DeclKind::Data(_) | DeclKind::Def(..)) {
            let kind = std::mem::discriminant(&first.kind);
            declarations
                .iter()
                .take_while(|decl| std::mem::discriminant(&decl.kind) == kind)
                .count()
        } else {
            1
        };
        let (group, remaining) = declarations.split_at(count);
        declarations = remaining;
        Some(group)
    })
}

#[cfg(test)]
mod tests;
