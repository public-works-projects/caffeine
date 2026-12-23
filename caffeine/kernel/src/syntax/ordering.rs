pub mod laws;

/// Names reserved for the built-in Ordering type, its constructors and compare.
pub fn reserved(name: &str) -> bool {
    matches!(name, "Ordering" | "Less" | "Equal" | "Greater" | "compare")
}

use super::Decl;

/// R-ORDER-01. A public AST may contain arbitrary symbols and proofs.
/// Recognize only the complete canonical declarations, including the proofs.
pub fn split(decls: &[Decl]) -> Option<(&[Decl], &[Decl])> {
    if decls.get(2)?.name != "Ordering" {
        return None;
    }
    let canonical = laws::declarations();
    let rest = decls.strip_prefix(canonical.as_slice())?;
    Some((&decls[..canonical.len()], rest))
}
