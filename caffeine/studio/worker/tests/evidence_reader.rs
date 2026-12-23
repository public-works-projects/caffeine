//! The interface's reader of arithmetic evidence, built here because the
//! interface itself builds only for the browser. The sentences and records
//! and lines are the language's own, as a run of its examples gave them.

#[path = "../../ui/src/evidence.rs"]
mod evidence;

use evidence::{By, Evidence, read, rounding, working};
use serde_json::json;

#[test]
fn a_cut_has_its_conclusion_and_the_rows_it_rests_on() {
    let data = json!({ "kind": "integer_cut",
        "conclusion": { "atom": 2, "negated": false, "text": "x + y <= 0" },
        "rows": [{ "atom": 0, "negated": false, "text": "2 * x + y <= 1", "assertion": 0,
                   "binding": "equality_side" },
                 { "atom": 1, "negated": false }] });
    let cut = read(&data).unwrap();
    assert_eq!(cut.conclusion(), Some(Some("x + y <= 0")));
    let rows = cut.rows();
    assert_eq!(rows[0].text.as_deref(), Some("2 * x + y <= 1"));
    assert_eq!(
        (rows[0].assertion, rows[0].binding.as_deref()),
        (Some(0), Some("equality_side"))
    );
    // Words the reply leaves out are unavailable, not made up.
    assert_eq!((rows[1].text.as_deref(), rows[1].assertion), (None, None));
    assert!(rows.iter().all(|row| row.coefficient.is_none()));
    // No derivation was captured: none is supplied.
    assert!(matches!(
        cut,
        Evidence::Cut {
            derivation: None,
            ..
        }
    ));
}

#[test]
fn a_cut_has_the_derivation_z3_reported_whole_or_not_at_all() {
    let rows = json!([{ "text": "2 * x + y <= 1" }, { "text": "x + 2 * y <= 1" }]);
    let cut = |hnf: serde_json::Value| {
        let data = json!({ "kind": "integer_cut", "conclusion": { "text": "x + y <= 0" },
            "rows": rows, "hnf": hnf });
        match read(&data) {
            Some(Evidence::Cut { derivation, .. }) => derivation,
            _ => panic!("not read"),
        }
    };
    let whole = cut(json!({ "pre_floor": "2/3", "floor": "0", "premises": [
        { "row": 0, "direction": "upper", "coefficient": "1/3" },
        { "row": 1, "direction": "lower", "coefficient": "1/3" }] }))
    .unwrap();
    assert_eq!(
        (whole.pre_floor.as_str(), whole.floor.as_str()),
        ("2/3", "0")
    );
    assert_eq!(whole.premises[0].coefficient, "1/3");
    assert!(!whole.premises[0].lower && whole.premises[1].lower);
    // A premise without its number, or of a row that is not there.
    let numberless = json!({ "pre_floor": "2/3", "floor": "0",
        "premises": [{ "row": 0, "direction": "upper" }] });
    assert_eq!(cut(numberless), None);
    let astray = json!({ "pre_floor": "2/3", "floor": "0",
        "premises": [{ "row": 5, "direction": "upper", "coefficient": "1" }] });
    assert_eq!(cut(astray), None);
}

#[test]
fn a_bound_and_a_conflict_have_each_row_with_its_number() {
    let data = json!({ "kind": "derived_bound", "conclusion": { "text": null }, "rows": [
        { "coefficient": "1", "text": "x - 2 * y >= 2", "assertion": 0 },
        { "coefficient": "2", "text": "y - 3 * z >= 2", "assertion": 1, "binding": "normalized" }] });
    let bound = read(&data).unwrap();
    assert_eq!(bound.conclusion(), Some(None));
    assert_eq!(bound.rows()[1].coefficient.as_deref(), Some("2"));
    let conflict = json!({ "kind": "linear_conflict", "rows": [{ "coefficient": "1/3" }] });
    let Some(Evidence::Conflict(rows)) = read(&conflict) else {
        panic!("not read");
    };
    assert_eq!(rows[0].coefficient.as_deref(), Some("1/3"));
    assert_eq!(read(&conflict).unwrap().conclusion(), None);
}

#[test]
fn a_rewrite_has_the_assertion_before_and_after() {
    let data = json!({ "kind": "rewrite", "assertion": 0, "terms": [],
        "before_text": "2 * n = 1", "after_text": null });
    let expected = Evidence::Rewrite {
        before: Some("2 * n = 1".to_owned()),
        after: None,
        assertion: Some(0),
    };
    assert_eq!(read(&data), Some(expected));
    assert_eq!(read(&json!({ "kind": "gomory", "rows": [] })), None);
}

#[test]
fn the_proposed_lines_of_a_cut_are_a_sum_and_its_rounding() {
    let lines = [
        "arith working1: -3 * x + -3 * y >= -2 by lin -1 a, -1 b",
        "arith working2: -1 * x + -1 * y >= 0 by round working1 3",
        "arith working3: false by lin 2 a, 2 b, 6 working2",
    ]
    .map(str::to_owned);
    let (sum, round) = rounding(&lines).unwrap();
    assert_eq!(sum.statement, "-3 * x + -3 * y >= -2");
    let parts = vec![
        ("-1".to_owned(), "a".to_owned()),
        ("-1".to_owned(), "b".to_owned()),
    ];
    assert_eq!(sum.by, By::Sum(parts));
    assert_eq!(round.statement, "-1 * x + -1 * y >= 0");
    let expected = By::Round {
        of: "working1".to_owned(),
        divisor: "3".to_owned(),
    };
    assert_eq!(round.by, expected);
    // Two roundings, or a rounding of a premise, are not that shape.
    let parity = [
        "arith working1: n >= 1 by round odd 2",
        "arith working2: -1 * n >= 0 by round odd 2",
        "arith working3: false by lin 1 working1, 1 working2",
    ]
    .map(str::to_owned);
    assert_eq!(rounding(&parity), None);
    assert_eq!(rounding(&parity[..1]), None);
    assert_eq!(working("arith w: x * x >= 0 by square x"), None);
    assert_eq!(working("use step(a)"), None);
}
