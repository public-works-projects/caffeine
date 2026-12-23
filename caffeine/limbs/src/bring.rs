//! Bring down one word into the little-endian division remainder.

/// Replace the remainder with its low words after shifting and adding `word`.
/// The division caller guarantees that the exact result fits.
pub(crate) fn bring(r: &mut [u32], mut word: u32) {
    let mut i = 0;
    while i < r.len() {
        std::mem::swap(&mut r[i], &mut word);
        i += 1;
    }
}
