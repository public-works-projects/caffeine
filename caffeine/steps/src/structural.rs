//! R-STEPS-06/07. [Gentzen1935I] Untersuchungen über das logische
//! Schließen I, II.2.21, p. 186 (UE, UB, OE, FE, FB). Project only
//! checked conjunctions. Introduce a disjunction only at a demand site.
//! No implicit case analysis, implication introduction or rule selection.
use crate::syntax::Formula;
use crate::{Result, Span, fail};
// R-STEPS-04. First confirm the written suffix or projection, then
// require the removed conditions. A grouped head can be consumed
// partially only when its precise remaining suffix is written.
pub(crate) fn requirements<'a, 'b>(
    instance: &'b Formula<'a>,
    written: &Formula,
    reason: &impl std::fmt::Display,
    span: &Span,
) -> Result<Vec<&'b Formula<'a>>> {
    let mut rest = instance;
    let mut required = Vec::new();
    while rest != written && !rest.parts().contains(&written) {
        let Formula::Implies(h, tail) = rest else {
            let message = if written.atom().is_some() {
                format!("{reason} concludes {rest}, not {written}")
            } else {
                format!(
                    "Remove only leading conditions from {instance}. This cannot give {written}"
                )
            };
            return fail("invalid", span.clone(), message);
        };
        if let Some(count) = residual(h, tail, written) {
            required.extend(h.parts().into_iter().take(count));
            break;
        }
        required.extend(h.parts());
        rest = tail;
    }
    Ok(required)
}
// Consume a nonempty proper prefix. Keep the tail unchanged, including
// grouping of later implications. One remaining part needs no wrapper.
pub(crate) fn residual(head: &Formula, tail: &Formula, written: &Formula) -> Option<usize> {
    let Formula::Implies(remain, end) = written else {
        return None;
    };
    let offset = head.parts().len().checked_sub(remain.parts().len())?;
    (offset > 0 && tail == end.as_ref() && head.parts()[offset..] == remain.parts())
        .then_some(offset)
}
