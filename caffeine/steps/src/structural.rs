//! R-STEPS-06/07. [Gentzen1935I] Untersuchungen über das logische
//! Schließen I, II.2.21, p. 186 (UE, UB, OE, FE, FB). Project only
//! checked conjunctions. Introduce a disjunction only at a demand site.
//! No implicit case analysis, implication introduction or rule selection.
use crate::key::Key;
use crate::syntax::Formula;
use crate::{Result, Span, fail};
// R-STEPS-21. Preserve the authored premise order on forward uses.
// Other orientations use sorted multiset subtraction. In particular,
// no permutation of conditions requires guessing a new intermediate.
pub(crate) fn requirements<'a>(
    instance: &Formula<'a>,
    written: &Formula<'a>,
    reason: &impl std::fmt::Display,
    span: &Span,
) -> Result<Vec<Formula<'a>>> {
    let source = Key::of(instance);
    let target = Key::of(written);
    if source.projects(&target) {
        return Ok(vec![]);
    }
    if !matches!(&target, Key::Or(xs) if xs.is_empty()) {
        if let Some(required) = forward(instance, written) {
            return Ok(required.into_iter().cloned().collect());
        }
        if let Some(removed) = source.removed(&target) {
            return Ok(removed.into_iter().map(|x| x.negated().formula()).collect());
        }
    }
    if written.atom().is_none() {
        return fail(
            "invalid",
            span.clone(),
            format!("Cannot derive `{written}` from {reason}. Its statement is `{instance}`"),
        );
    }
    let mut tail = instance;
    while let Formula::Implies(_, next) = tail {
        tail = next;
    }
    fail(
        "invalid",
        span.clone(),
        format!("{reason} concludes {tail}, not {written}"),
    )
}

fn forward<'a, 'b>(instance: &'b Formula<'a>, written: &Formula) -> Option<Vec<&'b Formula<'a>>> {
    let mut rest = instance;
    let mut required = Vec::new();
    while rest != written && !rest.parts().contains(&written) {
        let Formula::Implies(h, tail) = rest else {
            return None;
        };
        if let Some(count) = residual(h, tail, written) {
            required.extend(h.parts().into_iter().take(count));
            break;
        }
        required.extend(h.parts());
        rest = tail;
    }
    Some(required)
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
