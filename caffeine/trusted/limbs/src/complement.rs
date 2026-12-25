// Little-endian carry/borrow passes. For the schoolbook subtraction
// algorithm see [MelquiondRieuHelft2023], WhyMP, §3.1.

fn padded(d: &[u32], i: usize) -> u32 {
    if i < d.len() { d[i] } else { 0 }
}

fn difference_word(a: u32, b: u32, borrow: u64) -> (u32, u64) {
    // Bias by one radix so the widened subtraction is nonnegative even
    // when the lower word borrows. The high word then determines the borrow.
    let v = ((1u64 << 32) + (b as u64)) - (a as u64) - borrow;
    (v as u32, 1 - (v >> 32))
}

fn carry_difference(r: &mut [u32], d: &[u32]) -> u64 {
    let mut borrow = 0;
    let mut i = 0;
    while i < r.len() {
        let (digit, next) = difference_word(r[i], padded(d, i), borrow);
        r[i] = digit;
        borrow = next;
        i += 1;
    }
    borrow
}

// The caller proves d has no words beyond r and its value is at least r.
pub(crate) fn complement(r: &mut [u32], d: &[u32]) {
    carry_difference(r, d);
}
