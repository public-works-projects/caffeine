fn quotient(top: u64, divisor: u64) -> u32 {
    let guess = top / divisor;
    if guess == 0 { 1 } else { guess as u32 }
}

fn scaled_quotient(top: u64, head: u64, next: u64, base: u64, divisor: u64) -> u32 {
    let scale = base / divisor;
    // The unread lower words can approach the next word plus one.
    // Round up that entire interval after scaling.
    let carry = ((next + 1) * scale - 1) / base + 1;
    quotient(top * scale, head * scale + carry)
}

/// Estimate a positive quotient digit without overshooting it.
/// The remainder has one extra word, `used` is the positive divisor length,
/// and the quotient of `r` by `d` fits in a single word.
pub(crate) fn estimate(r: &[u32], d: &[u32], used: usize) -> u32 {
    let k = used - 1;
    let base = u32::MAX as u64 + 1;
    let top = (r[used] as u64) * base + r[k] as u64;
    let head = d[k] as u64;
    let divisor = head + 1;
    if k != 0 && head != 0 && head < base / 2 {
        scaled_quotient(top, head, d[k - 1] as u64, base, divisor)
    } else {
        quotient(top, divisor)
    }
}
