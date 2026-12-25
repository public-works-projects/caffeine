//! Signed, little-endian integers with a canonical result prefix.
use crate::{canonical::canonical, magnitude, multiply};

fn sum_length(out: usize, x: usize, y: usize) -> bool {
    let n = if x < y { y } else { x };
    out > n && out - n == 1
}

// The caller reserves an extra word, so the sum fits. The magnitude
// comparison determines the larger operand before a difference is written.
fn write_sum(out: &mut [u32], x: &[u32], nx: bool, y: &[u32], ny: bool) -> bool {
    if nx == ny {
        magnitude::plus(out, x, y);
        nx
    } else if magnitude::ge(x, y) {
        magnitude::minus(out, x, y);
        nx
    } else {
        magnitude::minus(out, y, x);
        ny
    }
}

/// Add signed magnitudes. A wrong destination length leaves it unchanged.
pub fn add(out: &mut [u32], x: &[u32], nx: bool, y: &[u32], ny: bool) -> Option<(bool, usize)> {
    if !sum_length(out.len(), x.len(), y.len()) {
        return None;
    }
    let negative = write_sum(out, x, nx, y, ny);
    Some(canonical(out, negative))
}

/// Subtract signed magnitudes. A wrong destination length leaves it unchanged.
pub fn sub(out: &mut [u32], x: &[u32], nx: bool, y: &[u32], ny: bool) -> Option<(bool, usize)> {
    add(out, x, nx, y, !ny)
}

/// Compare signed magnitudes, including either sign of zero.
pub fn less(x: &[u32], nx: bool, y: &[u32], ny: bool) -> bool {
    if nx == ny {
        if nx {
            !magnitude::ge(y, x)
        } else {
            !magnitude::ge(x, y)
        }
    } else if nx {
        !magnitude::ge(&[], x) || !magnitude::ge(&[], y)
    } else {
        false
    }
}

/// Multiply signed magnitudes. A wrong destination length leaves it unchanged.
pub fn mul(out: &mut [u32], x: &[u32], nx: bool, y: &[u32], ny: bool) -> Option<(bool, usize)> {
    if !multiply(out, x, y) {
        return None;
    }
    Some(canonical(out, nx != ny))
}
