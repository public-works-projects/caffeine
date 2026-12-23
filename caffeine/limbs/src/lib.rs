//! Verified arithmetic on caller-owned, little-endian limb slices.
//! A sign of `true` means negative. Inputs may be zero-padded. A signed
//! result supplies its canonical sign and the length of the used prefix.
//! Allocate max(m, n) + 1 words for signed addition or subtraction and
//! m + n for multiplication. Reject a failed operation before reading output.
//!
//! ```
//! use caffeine_limbs::{decimal::parse, euclidean::div_rem};
//! let mut x = [0; 2];
//! let (negative, _) = parse(&mut x, b"17", true).unwrap();
//! let mut r = [0; 2];
//! let (sign, n, m) = div_rem(&mut x, negative, &[5], false, &mut r).unwrap();
//! assert!(sign);
//! assert_eq!(&x[..n], &[4]);
//! assert_eq!(&r[..m], &[3]); // -17 = -4 * 5 + 3
//! ```
#![forbid(unsafe_code)]

// [MelquiondRieuHelft2023] WhyMP, basecase multiplication and addmul_1.
// Each caller reserves x.len() limbs at offset. The largest intermediate
// is (B-1)^2 + (B-1) + (B-1) = B^2-1 for B = 2^32.
fn row(acc: &mut [u32], x: &[u32], y: u32, offset: usize) -> u64 {
    let mut carry = 0u64;
    let mut i = 0;
    while i < x.len() {
        let j = offset + i;
        let v = (x[i] as u64) * (y as u64) + (acc[j] as u64) + carry;
        acc[j] = v as u32;
        carry = v >> 32;
        i += 1;
    }
    carry
}

/// Mismatched lengths leave acc alone. Overflow writes the low limbs.
pub fn add_mul(acc: &mut [u32], x: &[u32], y: u32) -> bool {
    acc.len() == x.len() && row(acc, x, y, 0) == 0
}

/// Exact unsigned product, little-endian. Mismatched lengths leave out alone.
pub fn multiply(out: &mut [u32], x: &[u32], y: &[u32]) -> bool {
    if out.len() < x.len() || out.len() - x.len() != y.len() {
        return false;
    }
    out.fill(0);
    let mut j = 0;
    while j < y.len() {
        let carry = row(out, x, y[j], j);
        out[j + x.len()] = carry as u32;
        j += 1;
    }
    true
}

/// Replace a signed magnitude by the magnitude of its floor quotient.
/// The input sign stays external. Zero divisor leaves the input unchanged.
pub fn floor_div(mag: &mut [u32], negative: bool, divisor: u32) -> bool {
    if divisor == 0 {
        return false;
    }
    let r = by_word(mag, divisor);
    if negative && r > 0 {
        return increment(mag);
    }
    true
}

fn by_word(mag: &mut [u32], divisor: u32) -> u32 {
    let mut r = 0u64;
    let mut i = mag.len();
    while i > 0 {
        i -= 1;
        let v = (r << 32) + (mag[i] as u64);
        mag[i] = (v / (divisor as u64)) as u32;
        r = v % (divisor as u64);
    }
    r as u32
}

fn increment(mag: &mut [u32]) -> bool {
    let mut i = 0;
    while i < mag.len() {
        if mag[i] != u32::MAX {
            mag[i] += 1;
            return true;
        }
        mag[i] = 0;
        i += 1;
    }
    false
}

/// Separate sparse lookup probe. A missing key gives zero. Malformed
/// entries anywhere in the table invalidate the entire lookup.
pub fn coefficient(sorted: &[(u32, i32)], key: u32) -> Option<i32> {
    let mut i = 0;
    let mut value = 0;
    while i < sorted.len() {
        let (k, c) = sorted[i];
        if c == 0 || (i > 0 && sorted[i - 1].0 >= k) {
            return None;
        }
        if k == key {
            value = c;
        }
        i += 1;
    }
    Some(value)
}

pub mod bits;
mod bring;
pub mod canonical;
mod complement;
pub mod decimal;
mod estimate;
pub mod euclidean;
pub mod magnitude;
mod reduce;
pub mod round;
pub mod signed;
