//! R-ORDER-01. The caller assigns one slot per checked constructor.
//! A successful claim fills a previously empty slot.
pub(super) fn claim(seen: &mut [bool], index: usize) -> bool {
    if seen[index] {
        return false;
    }
    seen[index] = true;
    true
}

// Return the length when every slot has been claimed.
pub(super) fn first_missing(seen: &[bool]) -> usize {
    let mut index = 0;
    while index < seen.len() {
        if !seen[index] {
            return index;
        }
        index += 1;
    }
    index
}
