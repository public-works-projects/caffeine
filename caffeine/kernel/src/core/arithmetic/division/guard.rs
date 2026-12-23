use super::{BOOL, Budget, INT, Kind, Result, Term, invalid};
use crate::core::arithmetic::normalize::{MAX_ATOM_SIZE, measure};

pub(super) enum Sign {
    Nonzero,
    Negative,
    Positive,
}

pub(super) fn check(premise: &Term, divisor: &Term, work: &mut Budget) -> Result<Sign> {
    if divisor.sort() != INT {
        return Err(invalid("division requires an integer divisor"));
    }
    if zero(divisor) {
        return Err(invalid("division working requires a nonzero divisor"));
    }
    let mismatch = || invalid("expected a whole nonzero or strict sign guard for the divisor");
    let (a, b, a_sign, b_sign) = operands(premise).ok_or_else(mismatch)?;
    let (actual, sign) = if zero(b) {
        (a, a_sign)
    } else if zero(a) {
        (b, b_sign)
    } else {
        return Err(mismatch());
    };
    if actual.sort() != INT {
        return Err(mismatch());
    }
    if matches_divisor(premise, divisor, actual, work)? {
        Ok(sign)
    } else {
        Err(mismatch())
    }
}

pub(super) fn identity(premise: &Term, divisor: &Term, work: &mut Budget) -> Result<()> {
    if matches!(premise.kind(), Kind::Eq(..)) {
        require_zero(Some(premise), divisor, work)
    } else {
        check(premise, divisor, work).map(|_| ())
    }
}

pub(super) fn require_zero(
    premise: Option<&Term>,
    divisor: &Term,
    work: &mut Budget,
) -> Result<()> {
    let mismatch = || {
        invalid(
            "expected a literal zero divisor or an earlier whole equality to zero for the divisor",
        )
    };
    let Some(premise) = premise else {
        return if zero(divisor) {
            Ok(())
        } else {
            Err(mismatch())
        };
    };
    let Kind::Eq(a, b) = premise.kind() else {
        return Err(mismatch());
    };
    if premise.sort() != BOOL {
        return Err(mismatch());
    }
    let actual = if zero(b) {
        a
    } else if zero(a) {
        b
    } else {
        return Err(mismatch());
    };
    if actual.sort() == INT && matches_divisor(premise, divisor, actual, work)? {
        Ok(())
    } else {
        Err(mismatch())
    }
}

fn matches_divisor(
    premise: &Term,
    divisor: &Term,
    actual: &Term,
    work: &mut Budget,
) -> Result<bool> {
    let premise_size = measured(premise, work)?;
    let divisor_size = measured(divisor, work)?;
    // Prepay the structural comparison even when the terms differ.
    work.spend(premise_size + divisor_size)?;
    Ok(divisor == actual)
}

fn operands(premise: &Term) -> Option<(&Term, &Term, Sign, Sign)> {
    if premise.sort() != BOOL {
        return None;
    }
    match premise.kind() {
        Kind::Imp(equal, bottom) if equal.sort() == BOOL && bottom.sort() == BOOL => {
            if let Kind::Eq(a, b) = equal.kind()
                && matches!(bottom.kind(), Kind::False)
            {
                Some((a, b, Sign::Nonzero, Sign::Nonzero))
            } else {
                None
            }
        }
        Kind::App(name, args) => match (name.as_str(), args.as_slice()) {
            ("$int.lt", [a, b]) => Some((a, b, Sign::Negative, Sign::Positive)),
            ("$int.gt", [a, b]) => Some((b, a, Sign::Negative, Sign::Positive)),
            _ => None,
        },
        _ => None,
    }
}

fn zero(term: &Term) -> bool {
    term.sort() == INT
        && matches!(term.kind(), Kind::App(name, args) if name == "$int.0" && args.is_empty())
}

fn measured(term: &Term, work: &mut Budget) -> Result<usize> {
    let mut available = MAX_ATOM_SIZE;
    measure(term, 0, &mut available, work)?;
    Ok(MAX_ATOM_SIZE - available)
}
