//! Unsigned little-endian arithmetic. Missing high words are zero.

pub(crate) fn word(input: &[u32], i: usize) -> u32 {
    if i < input.len() { input[i] } else { 0 }
}

pub fn ge(x: &[u32], y: &[u32]) -> bool {
    let mut i = if x.len() >= y.len() { x.len() } else { y.len() };
    while i > 0 {
        i -= 1;
        let a = word(x, i);
        let b = word(y, i);
        if a != b {
            return a > b;
        }
    }
    true
}

fn complemented(word: u32, complement: bool) -> u32 {
    if complement { u32::MAX - word } else { word }
}

// The carry invariant follows [AeneasTutorial2026]'s add_with_carry_loop_spec
// (6aaefc2). Complementing y at the destination width and starting with
// carry one computes x + B^n - y. The final carry records absence of borrow.
fn sum(out: &mut [u32], x: &[u32], y: &[u32], complement: bool, mut carry: u64) -> u64 {
    let mut i = 0;
    while i < out.len() {
        let a = word(x, i);
        let b = complemented(word(y, i), complement);
        let v = (a as u64) + (b as u64) + carry;
        out[i] = v as u32;
        carry = v >> 32;
        i += 1;
    }
    carry
}

/// False on insufficient output width (unchanged) or overflow (low words written).
pub fn plus(out: &mut [u32], x: &[u32], y: &[u32]) -> bool {
    if out.len() < x.len() || out.len() < y.len() {
        return false;
    }
    sum(out, x, y, false, 0) == 0
}

/// False on insufficient output width (unchanged) or borrow (low words written).
pub fn minus(out: &mut [u32], x: &[u32], y: &[u32]) -> bool {
    if out.len() < x.len() || out.len() < y.len() {
        return false;
    }
    sum(out, x, y, true, 1) != 0
}
