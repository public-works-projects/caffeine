//! Source spellings for rank-checked scalar observations.
use super::word;
use serde_json::Value;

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
        Some(d) if digits(d) && !matches!(d, "0" | "1") && numerator != "0" => {
            Some(format!("divReal({numerator}.0, {d}.0)"))
        }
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

pub(super) fn real_division<'a>(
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

pub(super) fn application_head(
    value: &Value,
    kind: u64,
    ty: &Value,
    args: &[Value],
) -> Option<String> {
    if kind == word::BNUM {
        return word::literal(value, ty, args);
    }
    if value.get("indexed").is_some() {
        return word::indexed(value, kind, ty, args);
    }
    if let Some(name) = value
        .as_str()
        .and_then(|name| word::application(name, kind, ty, args))
    {
        return Some(name);
    }
    let rank = match kind {
        526 => "$mixed.real",
        527 => "$mixed.floor",
        528 => "$mixed.is_integer",
        _ => return super::head(value, kind),
    };
    let conversion = crate::parser::mixed::rank(rank)?;
    if value == conversion.native
        && ty == conversion.output
        && let [arg] = args
        && has_sort(arg, conversion.input)
    {
        return Some(conversion.source.into());
    }
    super::head(value, kind)
}

pub(super) fn call(kind: u64) -> &'static str {
    if kind == 523 {
        "divEuclid"
    } else {
        "remEuclid"
    }
}

pub(super) fn division<'a>(
    name: &str,
    kind: u64,
    ty: &Value,
    args: &'a [Value],
) -> Option<(&'a Value, &'a Value)> {
    let [left, right] = args else { return None };
    (matches!((name, kind), ("div", 523) | ("mod", 525))
        && ty == "Int"
        && has_sort(left, "Int")
        && has_sort(right, "Int"))
    .then_some((left, right))
}

fn has_sort(node: &Value, expected: &str) -> bool {
    match node.as_array().map(Vec::as_slice) {
        Some([tag, _, _, sort, _]) if tag == "app" => sort == expected,
        Some([tag, _, sort]) if tag == "var" => sort == expected,
        _ => false,
    }
}
