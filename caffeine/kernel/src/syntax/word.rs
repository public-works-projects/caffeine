//! FW-RANK. [SMTLIBBitVectors27], FixedSizeBitVectors 2.7, :sorts-description
//! and :definition. Caffeine restricts widths to 1–64 and keeps one
//! canonical in-range unsigned payload per literal.

const OPERATORS: [(&str, &str); 10] = [
    ("wordAdd", "$word.add"),
    ("wordSub", "$word.sub"),
    ("wordUlt", "$word.ult"),
    ("wordSlt", "$word.slt"),
    ("wordUle", "$word.ule"),
    ("wordSle", "$word.sle"),
    ("wordUaddo", "$word.uaddo"),
    ("wordSaddo", "$word.saddo"),
    ("wordUsubo", "$word.usubo"),
    ("wordSsubo", "$word.ssubo"),
];

fn decimal(text: &str, max_digits: usize) -> Option<u64> {
    if text.is_empty()
        || text.len() > max_digits
        || (text != "0" && text.starts_with('0'))
        || !text.bytes().all(|digit| digit.is_ascii_digit())
    {
        return None;
    }
    text.parse().ok()
}

fn index(text: &str) -> Option<u32> {
    let width = decimal(text, 2)? as u32;
    (1..=64).contains(&width).then_some(width)
}

/// The width of one canonical builtin sort leaf.
pub fn width(sort: &str) -> Option<u32> {
    index(sort.strip_prefix("Word[")?.strip_suffix(']')?)
}

/// Decode the internal literal spelling after checking width and payload.
pub fn literal(head: &str) -> Option<(u32, u64)> {
    let (width, value) = head.strip_prefix("$word.")?.split_once('.')?;
    let width = index(width)?;
    let value = decimal(value, 20)?;
    (width == 64 || value < (1u64 << width)).then_some((width, value))
}

pub fn operator(head: &str) -> Option<&'static str> {
    OPERATORS
        .iter()
        .find(|(_, key)| *key == head)
        .map(|(name, _)| *name)
}

pub fn rank(source: &str) -> Option<&'static str> {
    OPERATORS
        .iter()
        .find(|(name, _)| *name == source)
        .map(|(_, key)| *key)
}

pub fn reserved(name: &str) -> bool {
    matches!(name, "Word" | "word" | "$word")
        || name.starts_with("Word[")
        || name.starts_with("$word.")
        || rank(name).is_some()
}
