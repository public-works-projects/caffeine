//! Fixed-capacity schoolbook base conversion, in the sense of [MelquiondRieuHelft2023] WhyMP §3.5
//! (https://guillaume.melquiond.fr/doc/21-jsc.pdf#page=12).

fn carry_decimal(out: &mut [u32], mut carry: u64) -> u64 {
    let mut i = 0;
    while i < out.len() {
        let word = 10 * (out[i] as u64) + carry;
        out[i] = word as u32;
        carry = word >> 32;
        i += 1;
    }
    carry
}

#[expect(
    clippy::manual_range_contains,
    reason = "Keep digit comparisons explicit in the extracted model. is_ascii_digit needs an external axiom."
)]
fn push_byte(out: &mut [u32], byte: u8) -> bool {
    if byte < b'0' || byte > b'9' {
        return false;
    }
    carry_decimal(out, (byte - b'0') as u64) == 0
}

fn parse_digits(out: &mut [u32], digits: &[u8]) -> bool {
    let mut i = 0;
    while i < digits.len() {
        if !push_byte(out, digits[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// Parse a nonempty ASCII magnitude into `out`, clearing it on failure.
/// Leading zeros are accepted and zero has a false sign.
pub fn parse(out: &mut [u32], digits: &[u8], negative: bool) -> Option<(bool, usize)> {
    out.fill(0);
    if digits.is_empty() {
        return None;
    }
    if parse_digits(out, digits) {
        return Some(crate::canonical::canonical(out, negative));
    }
    out.fill(0);
    None
}
