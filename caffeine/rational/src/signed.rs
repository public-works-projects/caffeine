//! E-06 adapter. [MelquiondRieuHelft2023] WhyMP §2.3. Transport the
//! exact little-endian magnitude, checking the returned canonical prefix.
//! BigInt is storage. Conversion to and from it lies outside the proof.
use super::{Budget, Error, Result, words};
use caffeine_limbs::{canonical, signed};
use num_bigint::{BigInt, Sign};
use std::cmp::Ordering;

pub(super) fn unpack(mut digits: Vec<u32>, negative: bool, used: usize) -> Result<BigInt> {
    if used > digits.len() {
        return Err(Error::Invalid);
    }
    digits.truncate(used);
    if !canonical::valid(&digits, negative) {
        return Err(Error::Invalid);
    }
    Ok(BigInt::new(
        if negative { Sign::Minus } else { Sign::Plus },
        digits,
    ))
}

fn pack(value: &BigInt) -> (bool, Vec<u32>) {
    let (sign, digits) = value.to_u32_digits();
    (sign == Sign::Minus, digits)
}

pub(super) fn sum(a: &BigInt, b: &BigInt, work: &mut Budget) -> Result<BigInt> {
    let size = 1 + words(a).max(words(b));
    work.spend(size)?;
    let (nx, x) = pack(a);
    let (ny, y) = pack(b);
    let mut out = vec![0; size];
    let (negative, used) = signed::add(&mut out, &x, nx, &y, ny).ok_or(Error::Invalid)?;
    unpack(out, negative, used)
}

pub(super) fn product(a: &BigInt, b: &BigInt, work: &mut Budget) -> Result<BigInt> {
    work.spend((1 + words(a)) * (1 + words(b)))?;
    let (nx, x) = pack(a);
    let (ny, y) = pack(b);
    let mut out = vec![0; x.len() + y.len()];
    let (negative, used) = signed::mul(&mut out, &x, nx, &y, ny).ok_or(Error::Invalid)?;
    unpack(out, negative, used)
}

pub(super) fn compare(a: &BigInt, b: &BigInt, work: &mut Budget) -> Result<Ordering> {
    work.spend(1 + words(a).max(words(b)))?;
    let (nx, x) = pack(a);
    let (ny, y) = pack(b);
    Ok(if signed::less(&x, nx, &y, ny) {
        Ordering::Less
    } else if signed::less(&y, ny, &x, nx) {
        Ordering::Greater
    } else {
        Ordering::Equal
    })
}
