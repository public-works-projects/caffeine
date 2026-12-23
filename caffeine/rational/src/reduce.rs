//! [BrentZimmermann053] Brent and Zimmermann, Modern Computer Arithmetic,
//! v0.5.3 §1.6.1 Algorithm 1.16. RR-COEFF chooses the simple Euclidean
//! sequence to debit each remainder step separately. E-06 also checks
//! both exact divisions. No unmetered backend gcd is used.
use super::{Budget, Error, Result, words};
use caffeine_limbs::{canonical, euclidean};
use num_bigint::{BigInt, Sign};
use num_traits::One;

pub(super) fn cancel(n: BigInt, d: BigInt, work: &mut Budget) -> Result<(BigInt, BigInt)> {
    if d.is_one() || n.bits() == 1 {
        return Ok((n, d));
    }
    work.spend(1 + words(&n) + words(&d))?;
    let mut a = n.magnitude().to_u32_digits();
    let mut b = d.magnitude().to_u32_digits();
    while !b.is_empty() {
        if b == [1] {
            return Ok((n, d));
        }
        let r = divide(&mut a, &b, work)?;
        a = b;
        b = r;
    }
    let n = exact(n, &a, work)?;
    let d = exact(d, &a, work)?;
    Ok((n, d))
}

fn exact(value: BigInt, divisor: &[u32], work: &mut Budget) -> Result<BigInt> {
    work.spend(1 + words(&value))?;
    let (sign, mut q) = value.to_u32_digits();
    if !divide(&mut q, divisor, work)?.is_empty() || q.is_empty() || sign == Sign::NoSign {
        return Err(Error::Invalid);
    }
    work.spend(1 + q.len())?;
    let used = q.len();
    super::signed::unpack(q, sign == Sign::Minus, used)
}

// Local cost model. Charge the two input lengths plus each quotient
// position remaining after E-06 seeds the top b-1 digits.
fn divide(q: &mut Vec<u32>, d: &[u32], work: &mut Budget) -> Result<Vec<u32>> {
    let (a, b) = (q.len(), d.len());
    work.spend(1 + a + b + b * (a + 1).saturating_sub(b))?;
    if d.is_empty() || !canonical::valid(d, false) || !canonical::valid(q, false) {
        return Err(Error::Invalid);
    }
    let mut r = vec![0; b + 1];
    let (negative, qn, rn) =
        euclidean::div_rem(q, false, d, false, &mut r).ok_or(Error::Invalid)?;
    if negative || qn > a || rn > b {
        return Err(Error::Invalid);
    }
    q.truncate(qn);
    r.truncate(rn);
    if !canonical::valid(&r, false) || !canonical::valid(q, false) {
        return Err(Error::Invalid);
    }
    Ok(r)
}
