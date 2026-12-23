//! R-ARITH-FW-01, FW-EVAL and FW-OV. [SMTLIBBitVectors27], FixedSizeBitVectors
//! 2.7, :definition. [SMTLIBQFBV27], QF_BV, :language and :extensions.
use super::{
    Budget, Result, invalid,
    normalize::{MAX_ATOM_SIZE, measure},
};
use crate::core::{BOOL, Kind, Term};
use crate::syntax::word;

struct Domain<'a> {
    sort: &'a str,
    bits: u32,
    modulus: i128,
}

impl<'a> Domain<'a> {
    fn for_operands(a: &'a Term, b: &Term) -> Result<Self> {
        let sort = a.sort();
        let bits = word::width(sort)
            .filter(|bits| (1..=64).contains(bits) && sort == b.sort())
            .ok_or_else(|| invalid("word working needs operands of the same supported width"))?;
        Ok(Self {
            sort,
            bits,
            modulus: (1u128 << bits) as i128,
        })
    }

    fn value(&self, term: &Term) -> Result<Option<u64>> {
        if term.sort() != self.sort {
            return Err(invalid("word operands must match the result width"));
        }
        let (name, args) = match term.kind() {
            Kind::App(name, args) => (name.as_str(), args.as_slice()),
            Kind::Local(_) => return Ok(None),
            _ => return Err(invalid("expected a word expression")),
        };
        let operation = match name {
            "$word.add" => Operation::Add,
            "$word.sub" => Operation::Sub,
            _ if name.starts_with("$word.") => return self.literal(name, args).map(Some),
            _ => return Ok(None),
        };
        let (a, b) = pair(args)?;
        let a = self.value(a)?;
        let b = self.value(b)?;
        Ok(a.zip(b).map(|(a, b)| self.wrap(operation, a, b)))
    }

    fn literal(&self, name: &str, operands: &[Term]) -> Result<u64> {
        match word::literal(name) {
            Some((bits, value))
                if operands.is_empty() && bits == self.bits && i128::from(value) < self.modulus =>
            {
                Ok(value)
            }
            _ => Err(invalid("invalid word literal or operation rank")),
        }
    }

    fn wrap(&self, operation: Operation, a: u64, b: u64) -> u64 {
        // The residue is below 2^w, including when w = 64.
        operation.exact(a.into(), b.into()).rem_euclid(self.modulus) as u64
    }

    fn signed(&self, bits: u64) -> i128 {
        let value = i128::from(bits);
        if value < self.modulus / 2 {
            value
        } else {
            value - self.modulus
        }
    }

    fn predicate(&self, name: &str, a: u64, b: u64) -> Result<bool> {
        let (ua, ub) = (i128::from(a), i128::from(b));
        let (sa, sb) = (self.signed(a), self.signed(b));
        let half = self.modulus / 2;
        Ok(match name {
            "$word.ult" => ua < ub,
            "$word.ule" => ua <= ub,
            "$word.slt" => sa < sb,
            "$word.sle" => sa <= sb,
            "$word.uaddo" => !(0..self.modulus).contains(&Operation::Add.exact(ua, ub)),
            "$word.usubo" => !(0..self.modulus).contains(&Operation::Sub.exact(ua, ub)),
            "$word.saddo" => !(-half..half).contains(&Operation::Add.exact(sa, sb)),
            "$word.ssubo" => !(-half..half).contains(&Operation::Sub.exact(sa, sb)),
            _ => return Err(invalid("expected a word comparison or overflow predicate")),
        })
    }
}

enum Operation {
    Add,
    Sub,
}

impl Operation {
    fn exact(self, a: i128, b: i128) -> i128 {
        match self {
            Self::Add => a + b,
            Self::Sub => a - b,
        }
    }
}

pub(super) fn check(work: &mut Budget, target: &Term) -> Result<()> {
    let mut remaining = MAX_ATOM_SIZE;
    measure(target, 0, &mut remaining, work)?;
    let size = MAX_ATOM_SIZE - remaining;
    // Prepay the evaluation pass. Sharing in Core does not discount visits.
    work.spend(size)?;
    let (atom, negated) = match target.kind() {
        Kind::Imp(atom, zero) if zero.sort() == BOOL && matches!(zero.kind(), Kind::False) => {
            (atom, true)
        }
        _ => (target, false),
    };
    if target.sort() != BOOL || atom.sort() != BOOL {
        return Err(invalid("word working needs a Boolean conclusion"));
    }
    let value = match atom.kind() {
        Kind::Eq(a, b) => equality(work, size, a, b, negated)?,
        Kind::App(name, args) => predicate(name, args)?,
        _ => {
            return Err(invalid(
                "expected a word equality, comparison or overflow predicate",
            ));
        }
    };
    if value != negated {
        Ok(())
    } else {
        Err(invalid(
            "word working does not establish the stated conclusion",
        ))
    }
}

fn predicate(name: &str, args: &[Term]) -> Result<bool> {
    let (a, b) = pair(args)?;
    let domain = Domain::for_operands(a, b)?;
    match (domain.value(a)?, domain.value(b)?) {
        (Some(a), Some(b)) => domain.predicate(name, a, b),
        _ => Err(invalid(
            "word comparison and overflow working need closed operands",
        )),
    }
}

fn equality(work: &mut Budget, size: usize, a: &Term, b: &Term, negated: bool) -> Result<bool> {
    let domain = Domain::for_operands(a, b)?;
    if let (Some(a), Some(b)) = (domain.value(a)?, domain.value(b)?) {
        return Ok(a == b);
    }
    if !negated {
        // Each orientation tests at most two structural equalities. Prepay
        // their visits before comparing potentially shared opaque expressions.
        work.spend(4 * size)?;
        if additive_inverse(a, b) || additive_inverse(b, a) {
            return Ok(true);
        }
    }
    Err(invalid(
        "word equality working needs closed operands or the additive inverse identity",
    ))
}

// Replacing the inner addition by its residue changes it by a multiple of
// the modulus. Subtracting the exact same term leaves the original residue.
fn additive_inverse(whole: &Term, original: &Term) -> bool {
    let Some((sum, decrement)) = binary(whole, "$word.sub") else {
        return false;
    };
    let Some((value, increment)) = binary(sum, "$word.add") else {
        return false;
    };
    value == original && increment == decrement
}

fn binary<'a>(term: &'a Term, operator: &str) -> Option<(&'a Term, &'a Term)> {
    match term.kind() {
        Kind::App(name, operands) if name == operator => pair(operands).ok(),
        _ => None,
    }
}

fn pair(args: &[Term]) -> Result<(&Term, &Term)> {
    match args {
        [a, b] => Ok((a, b)),
        _ => Err(invalid("word working expects exactly two operands")),
    }
}

#[cfg(test)]
mod tests;
