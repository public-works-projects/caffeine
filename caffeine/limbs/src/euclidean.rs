//! Euclidean division of signed magnitudes, least significant word first.
//! Each step appends a whole dividend limb and recovers a quotient digit
//! by subtracting lower estimates. See Estimate.lean for the bound.
use crate::bring::bring;
use crate::canonical::{canonical, used_len};
use crate::complement::complement;
use crate::estimate::estimate;
use crate::magnitude::ge;
use crate::reduce::sub_mul;

fn digit(r: &mut [u32], d: &[u32], used: usize, word: u32) -> u32 {
    bring(r, word);
    let mut q = 0;
    while ge(r, d) {
        let part = estimate(r, d, used);
        sub_mul(r, d, part);
        q += part;
    }
    q
}

// The first k-1 high limbs are smaller than any k-limb divisor. Move
// them to the remainder in one pass, skipping known zero quotient words.
fn seed(q: &mut [u32], r: &mut [u32], cut: usize) {
    let mut i = q.len();
    while i > cut {
        i -= 1;
        r[i - cut] = q[i];
        q[i] = 0;
    }
}

fn divide(q: &mut [u32], r: &mut [u32], d: &[u32], used: usize) {
    r.fill(0);
    if used == 1 {
        r[0] = crate::by_word(q, d[0]);
        return;
    }
    let skip = used - 1;
    let mut i = if q.len() > skip { q.len() - skip } else { 0 };
    seed(q, r, i);
    while i > 0 {
        i -= 1;
        q[i] = digit(r, d, used, q[i]);
    }
}

/// Replace the dividend magnitude `q` by the quotient magnitude and write
/// the nonnegative remainder into `r`. Return the canonical quotient sign,
/// quotient length and remainder length. Both signs of zero are accepted.
/// A zero divisor or a remainder buffer other than d.len()+1 words returns
/// None without changing either buffer.
pub fn div_rem(
    q: &mut [u32],
    negative: bool,
    d: &[u32],
    divisor_negative: bool,
    r: &mut [u32],
) -> Option<(bool, usize, usize)> {
    if r.len() <= d.len() || r.len() - d.len() != 1 {
        return None;
    }
    let used = used_len(d);
    if used == 0 {
        return None;
    }
    divide(q, r, d, used);
    if !adjust(q, negative, r, d) {
        return None;
    }
    let (sign, used) = canonical(q, negative != divisor_negative);
    Some((sign, used, used_len(r)))
}

// When -(ad+b) has b > 0, use -(a+1)d + (d-b). Since d >= 1,
// a+1 fits in the original dividend buffer. Exact quotients stay put.
fn adjust(q: &mut [u32], negative: bool, r: &mut [u32], d: &[u32]) -> bool {
    if negative && used_len(r) != 0 {
        complement(r, d);
        return crate::increment(q);
    }
    true
}
