//! Whether the lines of a definition give one answer for each input.
use super::frame::{doubtful, order, plain};
use super::glue::{Part, whole};
use super::lines::conditions;
use super::*;

// What must follow for two answers to agree. None if they are the same.
fn claim<'a>(one: &Answer<'a>, other: &Answer<'a>) -> Option<Formula<'a>> {
    use Answer::{Holds, Same, Value};
    Some(match (one, other) {
        (Value(one), Value(other)) if one != other => {
            let (one, other) = (one.min(other).clone(), one.max(other).clone());
            Formula::Atomic(Atom::Equal(one, other))
        }
        (Holds(one), Holds(other)) if one != other => Formula::False,
        (Same(formula), Holds(true)) | (Holds(true), Same(formula)) => formula.clone(),
        (Same(formula), Holds(false)) | (Holds(false), Same(formula)) => {
            Formula::Not(Box::new(formula.clone()))
        }
        (Same(one), Same(other)) if one != other => {
            let mut both = [one, other];
            both.sort_by_cached_key(|side| order(side));
            let [one, other] = both.map(|side| Box::new(side.clone()));
            Formula::Iff(one, other)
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

/// Two steps that may meet, and whether they differ if they do.
pub(super) struct Met<'a> {
    pub part: Part<'a>,
    pub never: bool,
}

impl<'a> Program<'a> {
    // [KraussFunctionsTutorial] "Avoiding automatic pattern splitting": two
    // lines may match one input if their answers are equal, one question for
    // each pair. Adapted: the equality is forced from the forms and the
    // conditions, and the lines themselves may not be used. That one function
    // then fits all lines is a local derivation, see `shrink`. The tutorial
    // has the same two duties under "Conditional equations", but neither it nor
    // [CockxEtAl2014] §5, Prop. 2, proves this for conditions that use the
    // function. The latter is about rewriting, and may use the lines themselves.
    // What the checker does not see is left for `proof valid`.
    pub(super) fn agree(
        &self,
        p: &Reader<'a>,
        body: &Body<'a>,
        work: &mut usize,
    ) -> Result<Vec<Part<'a>>> {
        let forms = &self.book.signature.forms;
        let stated = self.glue.contains_key(&(body.name, false));
        let (mut owed, mut first) = (vec![], None);
        'pairs: for (at, later) in body.entries.iter().enumerate() {
            for earlier in &body.entries[..at] {
                let Some(claim) = claim(&earlier.answer, &later.answer) else {
                    continue;
                };
                *work = work.saturating_sub(1);
                if apart(forms, &earlier.guard, &later.guard) {
                    continue;
                }
                let pair = [earlier, later];
                match self.met(body, pair, claim, work) {
                    Ok(None) => (),
                    Ok(Some(met)) => {
                        let sure = met.never && !doubtful(&met.part.guard);
                        if sure || body.leads_back {
                            return self.differ(p, body, (pair, &met), &[]);
                        }
                        owed.push((pair, met.part.clone()));
                        first.get_or_insert((pair, met));
                    }
                    // Then the first two are the mistake to show.
                    Err(_) if !stated && first.is_some() => break 'pairs,
                    Err(error) => return Err(error),
                }
            }
        }
        // One order, wherever the steps stand. What the parts before it show
        // is no part of its own.
        owed.sort_by_cached_key(|(_, part)| order(&part.says()));
        let mut parts = vec![];
        for (pair, part) in owed {
            if !self.shown(body, pair, &parts, &part, work)? {
                parts.push(part);
            }
        }
        match first {
            Some((pair, met)) if !stated => self.differ(p, body, (pair, &met), &parts),
            _ => Ok(parts),
        }
    }

    // What is to be shown where these two meet, if the checker does not see it.
    fn met(
        &self,
        body: &Body<'a>,
        lines: [&Entry<'a>; 2],
        claim: Formula<'a>,
        work: &mut usize,
    ) -> Result<Option<Met<'a>>> {
        let forms = &self.book.signature.forms;
        let span = &lines[1].span;
        let mut follows = |known: &[&Formula<'a>], claim: &Formula<'a>| {
            self.book
                .follows(&body.params, known, claim, (span, &mut *work))
        };
        let both: Vec<_> = lines.iter().flat_map(|line| &line.guard).collect();
        if follows(&both, &claim)? {
            return Ok(None);
        }
        let never = follows(&both, &Formula::Not(Box::new(claim.clone())))?;
        let part = Part {
            guard: plain(forms, lines.iter().flat_map(|line| &line.guard)),
            claim: if never { Formula::False } else { claim.clone() },
        };
        // It was put into other words. So see that it is enough.
        let says = part.says();
        let known: Vec<_> = both.into_iter().chain([&says]).collect();
        match follows(&known, &claim)? {
            true => Ok(Some(Met { part, never })),
            false => fail(
                "unsupported",
                span.clone(),
                "The checker cannot say what is to be shown here. Divide this line",
            ),
        }
    }

    // Whether the parts so far are enough here too.
    fn shown(
        &self,
        body: &Body<'a>,
        lines: [&Entry<'a>; 2],
        owed: &[Part<'a>],
        part: &Part<'a>,
        work: &mut usize,
    ) -> Result<bool> {
        let says = whole(owed);
        let known = lines.iter().flat_map(|line| &line.guard);
        let known: Vec<_> = known.chain([&says]).collect();
        self.book
            .follows(&body.params, &known, &part.claim, (&lines[1].span, work))
    }

    fn differ<T>(
        &self,
        p: &Reader<'a>,
        body: &Body<'a>,
        (lines, met): ([&Entry<'a>; 2], &Met<'a>),
        owed: &[Part<'a>],
    ) -> Result<T> {
        let [one, two] = lines.map(|entry| {
            let line = p.line_of(entry.span.start);
            format!("`{}` (line {line})", entry.spec)
        });
        let [earlier, later] = lines;
        let advice = self.overlap(body, lines, met, owed);
        fail(
            "invalid",
            later.span.clone(),
            format!(
                "{one} and {two} can both apply to one input, and it does not follow that they \
                 agree: {} and {}. {advice}",
                earlier.answer, later.answer
            ),
        )
    }
}
