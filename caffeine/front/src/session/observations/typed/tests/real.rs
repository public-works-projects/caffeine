use super::{Value, event, json, render, typed_events};
use crate::session::observations::typed::tree;

fn numeral(text: &str) -> Value {
    json!(["app", text, 512, "Real", []])
}

fn divided_literals() -> Value {
    json!(["app", "/", 522, "Real", [numeral("-1"), numeral("3")]])
}

#[test]
fn exact_numerals_and_division_share_the_named_source_spelling() {
    assert_eq!(tree::term(&numeral("1")).as_deref(), Some("1.0: Real"));
    assert_eq!(tree::term(&numeral("-1")).as_deref(), Some("-1.0: Real"));
    assert_eq!(
        tree::term(&numeral("-1/3")).as_deref(),
        Some("divReal(-1.0, 3.0): Real")
    );
    assert_eq!(
        tree::term(&divided_literals()).as_deref(),
        Some("divReal(-1.0, 3.0): Real")
    );
    let opaque = json!(["app", "/", 49167, "Real", [numeral("-1"), numeral("3")]]);
    assert_eq!(
        tree::term(&opaque).as_deref(),
        Some("\"/\"(-1.0: Real, 3.0: Real): Real")
    );
}

#[test]
fn real_conflict_display_preserves_typed_numeric_atoms_and_raw_terms() {
    let x = json!(["app", "x", 49167, "Real", []]);
    let y = json!(["app", "y", 49167, "Real", []]);
    let negative_y = json!(["app", "*", 521, "Real", [numeral("-1"), y]]);
    let sum = json!(["app", "+", 518, "Real", [x, negative_y]]);
    let bounded = json!(["app", "<=", 514, "Bool", [sum, numeral("1")]]);
    let terms = json!([bounded, numeral("-1/3"), divided_literals()]);
    let raw = [event(
        "arithmetic",
        json!({
            "kind": "linear_conflict",
            "terms": terms,
            "rows": [
                {"atom": 0, "negated": true, "coefficient": "1"},
                {"lhs": 1, "rhs": 2, "coefficient": "1/2"}
            ]
        }),
    )];
    let entries = typed_events(&raw);
    let data = &entries[0]["data"];
    assert_eq!(data["terms"], terms);
    assert_eq!(data["rows"][0]["text"], "not ((x + (-1.0 * y)) <= 1.0)");
    assert_eq!(
        data["rows"][1]["text"],
        "divReal(-1.0, 3.0) = divReal(-1.0, 3.0)"
    );
    let (_, descriptions) = render(&raw);
    assert!(descriptions[0].contains("1/2 × (divReal(-1.0, 3.0) = divReal(-1.0, 3.0))"));
}

#[test]
fn malformed_or_oversized_real_numerals_produce_no_whole_term_text() {
    let oversized = "1".repeat(1235);
    for text in ["1.)", "-0", "1/0", oversized.as_str()] {
        let value = numeral(text);
        assert!(tree::term(&value).is_none(), "{text}");
        assert!(tree::arithmetic_term(&value).is_none(), "{text}");
    }
}

#[test]
fn conversion_display_requires_the_captured_native_rank() {
    let n = json!(["app", "n", 49167, "Int", []]);
    let x = numeral("3");
    for (name, kind, output, argument, text) in [
        ("to_real", 526, "Real", &n, "toReal(n)"),
        ("to_int", 527, "Int", &x, "floorToInt(3.0)"),
        ("is_int", 528, "Bool", &x, "isInt(3.0)"),
        ("to_real", 526, "Real", &x, "to_real(3.0)"),
        ("toReal", 49167, "Real", &n, "\"toReal\"(n)"),
        ("floorToInt", 527, "Int", &x, "\"floorToInt\"(3.0)"),
        ("isInt", 49167, "Bool", &x, "\"isInt\"(3.0)"),
        ("real", 49167, "Real", &n, "real(n)"),
        ("floor", 49167, "Int", &x, "floor(3.0)"),
        ("is_integer", 49167, "Bool", &x, "is_integer(3.0)"),
        ("$caffeine.user.to_real", 49167, "Real", &n, "to_real(n)"),
    ] {
        let node = json!(["app", name, kind, output, [argument]]);
        assert_eq!(tree::arithmetic_term(&node).as_deref(), Some(text));
    }
}
