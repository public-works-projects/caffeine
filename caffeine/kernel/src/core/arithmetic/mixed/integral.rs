//! MR-ISINT. [SMTLIBRealsInts27], :definition and :notes.
//! MixedExtras.lean proves image introduction, the floor equivalence in both
//! polarities, and the literal test by the exact Euclidean residual.
use super::{BOOL, Budget, Kind, Result, Term, embedded, floor_of, invalid, normalize};

pub(super) fn check(work: &mut Budget, target: &Term, fact: Option<&Term>) -> Result<()> {
    let target_size = measured(target, work)?;
    let valid = if let Some(fact) = fact {
        let fact_size = measured(fact, work)?;
        // Comparison can try both equality orientations. Prepay traversals
        // of the measured terms, even if one orientation fails late.
        work.spend(2 * (target_size + fact_size))?;
        follows(target, fact)
    } else {
        let (x, positive) =
            predicate(target).ok_or_else(|| invalid("expected is_integer or its negation"))?;
        if embedded(x).is_some() {
            positive
        } else if matches!(x.kind(), Kind::App(head, args)
            if head.starts_with("$real.") && args.is_empty())
        {
            let (_, fractional) = normalize::literal_floor(x, work)?;
            positive != fractional
        } else {
            return Err(invalid(
                "integral requires an explicit Int embedding or an exact Real literal",
            ));
        }
    };
    if valid {
        Ok(())
    } else {
        Err(invalid(
            "the integrality rule does not establish this formula",
        ))
    }
}

fn measured(term: &Term, work: &mut Budget) -> Result<usize> {
    let mut available = normalize::MAX_ATOM_SIZE;
    normalize::measure(term, 0, &mut available, work)?;
    Ok(normalize::MAX_ATOM_SIZE - available)
}

fn follows(target: &Term, fact: &Term) -> bool {
    if let Some((x, positive)) = predicate(target) {
        // Any embedded integer witnesses integrality. To refute integrality
        // the disequality must concern the embedding of the exact floor.
        equality(fact, x, positive, !positive)
    } else if let Some((x, positive)) = predicate(fact) {
        equality(target, x, positive, true)
    } else {
        false
    }
}

fn proposition(term: &Term) -> Option<(&Term, bool)> {
    let (inner, positive) = term
        .as_negation()
        .map_or((term, true), |inner| (inner, false));
    (term.sort() == BOOL && inner.sort() == BOOL).then_some((inner, positive))
}

fn predicate(term: &Term) -> Option<(&Term, bool)> {
    let (inner, positive) = proposition(term)?;
    let Kind::App(head, args) = inner.kind() else {
        return None;
    };
    let [x] = args.as_slice() else { return None };
    (head == "$mixed.is_integer" && x.sort() == normalize::REAL).then_some((x, positive))
}

fn equality(formula: &Term, x: &Term, positive: bool, exact_floor: bool) -> bool {
    let Some((inner, polarity)) = proposition(formula) else {
        return false;
    };
    let Kind::Eq(a, b) = inner.kind() else {
        return false;
    };
    if positive != polarity {
        return false;
    }
    let matches = |real: &Term, cast: &Term| {
        embedded(cast).is_some_and(|n| (!exact_floor || floor_of(n) == Some(x)) && real == x)
    };
    matches(a, b) || matches(b, a)
}

#[cfg(test)]
mod tests;
