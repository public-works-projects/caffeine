//! The interface's reader of arithmetic evidence, built here because the
//! interface itself builds only for the browser. The sentences and records
//! are the language's own, as a run of its examples gave them.

#[path = "../../ui/src/evidence.rs"]
mod evidence;

use evidence::{Evidence, read};
use serde_json::json;

#[test]
fn a_cut_has_its_conclusion_and_the_rows_it_rests_on() {
    let data = json!({ "kind": "integer_cut", "conclusion": { "atom": 2, "negated": false },
        "rows": [{ "atom": 0, "negated": false }, { "atom": 1, "negated": false }] });
    let sentence = "Integer cut · conclusion ((y + x) <= 0) · support · \
                    (((2 * x) + y) <= 1), ((x + (2 * y)) <= 1)";
    let cut = read(sentence, &data).unwrap();
    assert_eq!(cut.conclusion(), Some("((y + x) <= 0)"));
    let rows: Vec<&str> = cut.rows().iter().map(|row| row.text.as_str()).collect();
    assert_eq!(rows, ["(((2 * x) + y) <= 1)", "((x + (2 * y)) <= 1)"]);
    assert!(cut.rows().iter().all(|row| row.coefficient.is_none()));
}

#[test]
fn a_conflict_has_each_row_with_its_number_and_its_tie() {
    let data = json!({ "kind": "linear_conflict", "rows": [
        { "assertion": 0, "atom": 0, "coefficient": "1/2", "negated": false },
        { "assertion": 3, "atom": 1, "binding": "normalized", "coefficient": "1", "negated": true },
        { "atom": 2, "coefficient": "18", "negated": false }] });
    let sentence = "Linear conflict · 1/2 × ((double(x) <= 5)), \
                    1 × (not ((x * y * z) >= 1)), 18 × ((f(x, y) >= 10))";
    let Some(Evidence::Conflict(rows)) = read(sentence, &data) else {
        panic!("not read");
    };
    assert_eq!(rows[0].coefficient.as_deref(), Some("1/2"));
    assert_eq!(rows[0].text, "(double(x) <= 5)");
    assert_eq!(rows[1].text, "not ((x * y * z) >= 1)");
    assert_eq!(
        (rows[1].assertion, rows[1].binding.as_deref()),
        (Some(3), Some("normalized"))
    );
    assert_eq!(
        (rows[2].text.as_str(), rows[2].assertion),
        ("(f(x, y) >= 10)", None)
    );
}

#[test]
fn a_rewrite_has_the_assertion_before_and_after() {
    let data = json!({ "kind": "rewrite", "assertion": 0, "terms": [] });
    let rewrite = read("Integer rewrite · ((2 * n) = 1) → false", &data).unwrap();
    let expected = Evidence::Rewrite {
        before: "((2 * n) = 1)".to_owned(),
        after: "false".to_owned(),
        assertion: Some(0),
    };
    assert_eq!(rewrite, expected);
}

#[test]
fn a_record_its_sentence_does_not_fit_is_left_to_the_sentence() {
    let two = json!({ "kind": "linear_conflict", "rows": [
        { "coefficient": "1", "atom": 0 }, { "coefficient": "1", "atom": 1 }] });
    assert_eq!(read("Linear conflict · 1 × ((x >= 1))", &two), None);
    assert_eq!(
        read("Linear conflict · 2 × ((x >= 1)), 1 × ((y >= 1))", &two),
        None
    );
    let unknown = json!({ "kind": "gomory", "rows": [] });
    assert_eq!(read("Something new · (x >= 1)", &unknown), None);
    assert_eq!(read("Integer rewrite", &json!({ "kind": "rewrite" })), None);
}
