use serde_json::Value;

use super::has_sort;

pub(super) fn numeral(text: &str) -> Option<String> {
    let (numerator, denominator) = text
        .split_once('/')
        .map_or((text, None), |(n, d)| (n, Some(d)));
    let magnitude = numerator.strip_prefix('-').unwrap_or(numerator);
    if !digits(magnitude) || numerator == "-0" {
        return None;
    }
    match denominator {
        None => Some(format!("{numerator}.0")),
        Some(d) if digits(d) && !matches!(d, "0" | "1") && numerator != "0" => Some(text.into()),
        _ => None,
    }
}

fn digits(text: &str) -> bool {
    // The exact input ceiling for a 4096-bit magnitude is 1234 decimal digits.
    !text.is_empty()
        && text.len() <= 1234
        && (text == "0" || !text.starts_with('0'))
        && text.bytes().all(|byte| byte.is_ascii_digit())
}

pub(super) fn division<'a>(
    name: &Value,
    kind: u64,
    sort: &Value,
    args: &'a [Value],
) -> Option<(&'a Value, &'a Value)> {
    let [left, right] = args else { return None };
    (name == "/"
        && kind == 522 // Z3_OP_DIV
        && sort == "Real"
        && has_sort(left, "Real")
        && has_sort(right, "Real"))
    .then_some((left, right))
}
