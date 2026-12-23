//! RR-DIV. [SMTLIBReals27], SMT-LIB Reals 2.7, :funs and :values.
//! Search uses exact bounded pairs and the local zero completion. Source
//! emits the named division operation, while wire coefficients keep ratios.
use super::polynomial::{gcd, number};
use caffeine_kernel::syntax::Expr;
use num_bigint::{BigInt, Sign};

pub(super) const COEFFICIENT_BITS: u64 = 384;
const LITERAL_DEPTH: usize = 16;
const LITERAL_NODES: usize = 64;

pub(super) fn fraction(expr: &Expr) -> Option<(BigInt, BigInt)> {
    let mut remaining = LITERAL_NODES;
    closed(expr, LITERAL_DEPTH, &mut remaining)
}

fn closed(expr: &Expr, depth: usize, remaining: &mut usize) -> Option<(BigInt, BigInt)> {
    *remaining = remaining.checked_sub(1)?;
    let depth = depth.checked_sub(1)?;
    match expr {
        Expr::Name(name) => parts(name),
        Expr::App(head, args) if head == "$real.div" => {
            let [left, right] = args.as_slice() else {
                return None;
            };
            let (n, d) = closed(left, depth, remaining)?;
            let (p, q) = closed(right, depth, remaining)?;
            if p.sign() == Sign::NoSign {
                return Some((BigInt::ZERO, 1.into()));
            }
            let (mut n, mut d) = (n * q, d * p);
            if d.sign() == Sign::Minus {
                n = -n;
                d = -d;
            }
            let (n, d) = reduced(&n, &d);
            (n.bits() <= COEFFICIENT_BITS && d.bits() <= COEFFICIENT_BITS).then_some((n, d))
        }
        _ => None,
    }
}

fn parts(name: &str) -> Option<(BigInt, BigInt)> {
    let (n, d) = name.strip_prefix("$real.")?.split_once('/')?;
    let (n, d) = (number(n)?, number(d)?);
    (d.sign() == Sign::Plus).then_some((n, d))
}

pub(super) fn weight(n: &BigInt, d: &BigInt) -> String {
    let (n, d) = reduced(n, d);
    if d == 1.into() {
        n.to_string()
    } else {
        quotient(&n, &d)
    }
}

pub(super) fn value(n: &BigInt, d: &BigInt) -> String {
    let (n, d) = reduced(n, d);
    if d == 1.into() {
        format!("{n}.0")
    } else {
        quotient(&n, &d)
    }
}

fn reduced(n: &BigInt, d: &BigInt) -> (BigInt, BigInt) {
    let common = gcd(n.clone(), d.clone());
    (n / &common, d / common)
}

fn quotient(n: &BigInt, d: &BigInt) -> String {
    format!("divReal({n}.0, {d}.0)")
}

// Keep an authored finite decimal as a literal in edited conclusions.
// Replacing its exact value with an application changes formula identity.
pub(super) fn decimal(name: &str) -> Option<String> {
    let (n, d) = parts(name)?;
    let mut residue = d.clone();
    let scale = factor(&mut residue, 2).max(factor(&mut residue, 5));
    if residue != 1.into() {
        return None;
    }
    if scale == 0 {
        return Some(format!("{n}.0"));
    }
    let magnitude = n.magnitude() * (BigInt::from(10).pow(scale) / d).magnitude();
    let sign = if n.sign() == Sign::Minus { "-" } else { "" };
    let width = scale as usize + 1;
    let digits = format!("{magnitude:0>width$}");
    let (whole, fractional) = digits.split_at(digits.len() - scale as usize);
    Some(format!("{sign}{whole}.{fractional}"))
}

fn factor(value: &mut BigInt, prime: u32) -> u32 {
    let mut count = 0;
    while (&*value % prime).sign() == Sign::NoSign {
        *value /= prime;
        count += 1;
    }
    count
}

#[cfg(test)]
mod tests;
