//! Whether the lines of a definition give one answer for each input.
use super::glue::Named;
use super::lines::conditions;
use super::*;

// What must follow for two answers to agree. None if they are the same.
fn claim<'a>(one: &Answer<'a>, other: &Answer<'a>) -> Option<Formula<'a>> {
    use Answer::{Holds, Same, Value};
    Some(match (one, other) {
        (Value(one), Value(other)) if one != other => {
            Formula::Atomic(Atom::Equal(one.clone(), other.clone()))
        }
        (Holds(one), Holds(other)) if one != other => Formula::False,
        (Same(formula), Holds(true)) | (Holds(true), Same(formula)) => formula.clone(),
        (Same(formula), Holds(false)) | (Holds(false), Same(formula)) => {
            Formula::Not(Box::new(formula.clone()))
        }
        (Same(one), Same(other)) if one != other => {
            Formula::Iff(Box::new(one.clone()), Box::new(other.clone()))
        }
        _ => return None,
    })
}

// Two forms for one value. Then there is nothing to ask.
pub(super) fn apart<'a>(forms: &Forms<'a>, one: &[Formula<'a>], other: &[Formula<'a>]) -> bool {
    fn clash(forms: &Forms, one: &Term, other: &Term) -> bool {
        let args = one.args.iter().flatten();
        let mut pairs = args.zip(other.args.iter().flatten());
        forms.of(one).is_some()
            && forms.of(other).is_some()
            && (one.name != other.name || pairs.any(|(a, b)| clash(forms, a, b)))
    }
    let mut seen = BTreeMap::<&Term, Vec<&Term>>::new();
    let guards = conditions(one).into_iter().chain(conditions(other));
    for test in guards {
        if let Formula::Atomic(Atom::Equal(value, form) | Atom::Is(value, form)) = test {
            let known = seen.entry(value).or_default();
            if known.iter().any(|old| clash(forms, old, form)) {
                return true;
            }
            known.push(form);
        }
    }
    false
}

impl<'a> Program<'a> {
    // [KraussFunctionsTutorial] "Avoiding automatic pattern splitting": two
    // lines may match one input if their answers are equal, one question for
    // each pair. Adapted: the equality is forced from the forms and the
    // conditions, and the lines themselves may not be used. That one function
    // then fits all lines is a local derivation, see `shrink`: neither the
    // tutorial nor [CockxEtAl2014] §5, Prop. 2, has such conditions. The latter
    // is about rewriting, and may use the lines themselves.
    // What the author names proofs for is asked again with what these say.
    pub(super) fn agree(
        &self,
        p: &Reader<'a>,
        body: &Body<'a>,
        named: &Named<'a>,
        work: &mut usize,
    ) -> Result<()> {
        let forms = &self.book.signature.forms;
        for (at, later) in body.entries.iter().enumerate() {
            for earlier in &body.entries[..at] {
                let Some(claim) = claim(&earlier.answer, &later.answer) else {
                    continue;
                };
                *work = work.saturating_sub(1);
                if apart(forms, &earlier.guard, &later.guard) {
                    continue;
                }
                let follows = |known: &[&Formula<'a>], claim: &Formula<'a>, work: &mut usize| {
                    ask(&later.span, work, |work| {
                        Core::follows(forms, known, claim, work)
                    })
                };
                let both: Vec<_> = earlier.guard.iter().chain(&later.guard).collect();
                let mut found = follows(&both, &claim, work)?;
                if !found && !named.facts.is_empty() {
                    let known: Vec<_> = both.into_iter().chain(&named.facts).collect();
                    found = follows(&known, &claim, work)?;
                }
                if !found {
                    let [one, two] = [earlier, later].map(|entry| {
                        let line = p.line_of(entry.span.start);
                        format!("`{}` (line {line})", entry.spec)
                    });
                    let show = self.overlap(body, named, [earlier, later], claim, work);
                    return fail(
                        "invalid",
                        later.span.clone(),
                        format!(
                            "{one} and {two} can both apply to one input, and it does not follow \
                             that they agree: {} and {}. Say in one of them when it applies{show}",
                            earlier.answer, later.answer
                        ),
                    );
                }
            }
        }
        Ok(())
    }
}
