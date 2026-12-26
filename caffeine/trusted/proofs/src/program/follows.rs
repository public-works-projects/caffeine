//! The one question that is asked about statements and the steps of functions:
//! does this follow from that? First by the rules alone. Then by calculating, if whole
//! numbers stand in the file: `n <= 0` and `n >= 1` never hold together.
use super::statements::ask;
use super::*;
use caffeine_language::syntax::{Formula, Term};
use caffeine_numbers::{Work, follows};
use caffeine_propagator::Core;

// How many cases of `A or B` one question may have.
const CASES: usize = 32;

// If one of several things holds, then what follows from each of them follows.
fn in_each_case<'a>(
    facts: &[Formula<'a>],
    claim: &Formula<'a>,
    whole: &dyn Fn(&Term<'a>) -> bool,
    (cases, work): (&mut usize, &mut Work),
) -> std::result::Result<bool, caffeine_numbers::Exhausted> {
    if follows(facts.iter(), claim, whole, work)? {
        return Ok(true);
    }
    let choice = facts.iter().enumerate().find_map(|(at, fact)| {
        let parts = match fact {
            Formula::Or(parts) => parts.clone(),
            Formula::Not(inner) => match &**inner {
                Formula::And(parts) => {
                    let not = |part: &Formula<'a>| Formula::Not(Box::new(part.clone()));
                    parts.iter().map(not).collect()
                }
                _ => return None,
            },
            _ => return None,
        };
        Some((at, parts))
    });
    let Some((at, parts)) = choice else {
        return Ok(false);
    };
    for part in parts {
        let Some(left) = cases.checked_sub(1) else {
            return Ok(false);
        };
        *cases = left;
        let mut facts = facts.to_vec();
        facts.remove(at);
        facts.extend(part.parts().into_iter().cloned());
        if !in_each_case(&facts, claim, whole, (&mut *cases, &mut *work))? {
            return Ok(false);
        }
    }
    Ok(true)
}

impl<'a> Book<'a> {
    pub(super) fn follows(
        &self,
        params: &[Parameter<'a>],
        known: &[&Formula<'a>],
        claim: &Formula<'a>,
        (span, work): (&Span, &mut usize),
    ) -> Result<bool> {
        let signature = &self.signature;
        ask(span, work, |work| {
            if Core::follows(&signature.forms, known, claim, work)? {
                return Ok(true);
            }
            if !signature.numbers {
                return Ok(false);
            }
            let whole = |term: &Term<'a>| {
                signature
                    .kind(term, params)
                    .is_some_and(|kind| kind.is_whole())
            };
            let mut left = Work(*work);
            let mut facts = vec![];
            for fact in known {
                facts.extend(fact.parts().into_iter().cloned());
            }
            let found = in_each_case(&facts, claim, &whole, (&mut CASES.clone(), &mut left));
            *work = left.0;
            // Too much to calculate is not known.
            Ok(found.unwrap_or(false))
        })
    }
}
