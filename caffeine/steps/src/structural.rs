//! R-STEPS-06/07. [Gentzen1935I] Untersuchungen über das logische
//! Schließen I, II.2.21, p. 186 (UE, UB, OE, FE, FB). Project only
//! checked conjunctions. Introduce a disjunction only at a demand site.
//! No implicit case analysis, implication introduction or rule selection.
use crate::replay::{Fact, Origin, Premise, Proof};
use crate::syntax::Formula;
use crate::{Result, Span, fail};

impl<'a> Proof<'a> {
    pub(crate) fn project(&mut self) {
        let source = self.facts.len() - 1;
        let fact = &self.facts[source];
        if let Formula::And(parts) = &fact.formula {
            let span = fact.span.clone();
            let parts = parts.clone();
            self.facts.extend(
                parts
                    .into_iter()
                    .enumerate()
                    .map(|(ordinal, formula)| Fact {
                        formula,
                        span: span.clone(),
                        origin: Origin::Part { source, ordinal },
                    }),
            );
        }
    }

    pub(crate) fn support(&self, formula: &Formula) -> Option<Vec<usize>> {
        support(&self.facts, formula)
    }

    // R-STEPS-04. First confirm the written suffix or projection, then
    // require the removed conditions. A grouped head can be consumed
    // partially only when its precise remaining suffix is written.
    pub(crate) fn inputs(
        &self,
        instance: &Formula<'a>,
        written: &Formula,
        reason: &impl std::fmt::Display,
        span: &Span,
    ) -> Result<Vec<Premise<'a>>> {
        let mut rest = instance;
        let mut required = Vec::new();
        while rest != written && !rest.parts().contains(written) {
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
                required.extend(&h.parts()[..count]);
                break;
            }
            required.extend(h.parts());
            rest = tail;
        }
        let mut inputs = Vec::new();
        for h in required {
            let Some(witnesses) = self.support(h) else {
                return fail("open", span.clone(), format!("{reason} needs {h}"));
            };
            inputs.push(Premise {
                needed: h.clone(),
                witnesses,
            });
        }
        Ok(inputs)
    }
}

// Consume a nonempty proper prefix. Keep the tail unchanged, including
// grouping of later implications. One remaining part needs no wrapper.
pub(crate) fn residual(head: &Formula, tail: &Formula, written: &Formula) -> Option<usize> {
    let Formula::Implies(remain, end) = written else {
        return None;
    };
    let offset = head.parts().len().checked_sub(remain.parts().len())?;
    (offset > 0 && tail == end.as_ref() && &head.parts()[offset..] == remain.parts())
        .then_some(offset)
}

// Exact occurrence wins. Keep the first supported alternative in source
// order and record only its witnesses. The input slice ends at the cursor.
pub(crate) fn support(facts: &[Fact], formula: &Formula) -> Option<Vec<usize>> {
    if let Some(i) = facts.iter().position(|f| &f.formula == formula) {
        return Some(vec![i]);
    }
    match formula {
        Formula::And(parts) => {
            let mut inputs = Vec::new();
            for part in parts {
                inputs.extend(support(facts, part)?);
            }
            Some(inputs)
        }
        Formula::Or(parts) => parts.iter().find_map(|part| support(facts, part)),
        _ => None,
    }
}
