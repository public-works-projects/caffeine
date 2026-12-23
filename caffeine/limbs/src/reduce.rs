//! In-place multiply-subtract for little-endian unsigned limbs.

// [MelquiondRieuHelft2023], §4, describes the submul_1 operation.
// Multiply the complemented divisor and seed the carry with q. If q is
// at most one limb, each wide intermediate is at most B*q + (B-1).
fn subtract_digits(r: &mut [u32], d: &[u32], q: u32) -> u64 {
    let mut carry = q as u64;
    let mut i = 0;
    while i < d.len() {
        let digit = (u32::MAX - d[i]) as u64;
        let t = digit * (q as u64) + carry + (r[i] as u64);
        r[i] = t as u32;
        carry = t >> 32;
        i += 1;
    }
    carry
}

fn subtract_tail(r: &mut [u32], mut i: usize, mut borrow: u64) {
    while borrow != 0 {
        let t = (1u64 << 32) + (r[i] as u64) - borrow;
        r[i] = t as u32;
        borrow = 1 - (t >> 32);
        i += 1;
    }
}

/// Subtract d*q from r. The divisor width must fit and the product must
/// be at most the original r. High zero padding is implicit.
pub(crate) fn sub_mul(r: &mut [u32], d: &[u32], q: u32) {
    if q == 0 {
        return;
    }
    let carry = subtract_digits(r, d, q);
    subtract_tail(r, d.len(), (q as u64) - carry);
}
