//! Canonical signed magnitude in little-endian order. The trimmed length
//! follows [MelquiondRieuHelft2023] WhyMP §2.3 (https://guillaume.melquiond.fr/doc/21-jsc.pdf#page=5).

pub(crate) fn used_len(x: &[u32]) -> usize {
    let mut used = x.len();
    while used != 0 {
        if x[used - 1] != 0 {
            break;
        }
        used -= 1;
    }
    used
}

/// Return the canonical sign and the size of the used prefix of `x`.
pub fn canonical(x: &[u32], negative: bool) -> (bool, usize) {
    let used = used_len(x);
    (negative && used != 0, used)
}

/// Test the used slice, where zero is the empty slice with a false sign.
pub fn valid(x: &[u32], negative: bool) -> bool {
    let used = x.len();
    if used == 0 {
        !negative
    } else {
        x[used - 1] != 0
    }
}
