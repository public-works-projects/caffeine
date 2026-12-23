use crate::canonical::used_len;

/// Count the bits in a little-endian magnitude, ignoring high zero words.
/// Return `None` when the bit count does not fit in `usize`.
pub fn bits(x: &[u32]) -> Option<usize> {
    let used = used_len(x);
    if used == 0 {
        return Some(0);
    }
    // Counting from the highest nonzero word follows [NumBigint048]'s
    // BigUint::bits. Multiply only the full lower words to avoid rejecting
    // a representable total when a full top word would overflow.
    let index = used - 1;
    let width = u32::BITS as usize;
    let high = width - x[index].leading_zeros() as usize;
    match index.checked_mul(width) {
        Some(low) => low.checked_add(high),
        None => None,
    }
}
