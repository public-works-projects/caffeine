//! R-WD-01. Advice runs independently of the submitted proof.
#![forbid(unsafe_code)]

use caffeine_front::service::{check_source, definedness_source};
use serde_json::Value;

fn advice(text: &str) -> Vec<Value> {
    let response: Value = serde_json::from_str(&definedness_source(text)).unwrap();
    assert_eq!(response["status"], "advice", "{text}\n{response}");
    assert!(response.get("checked").is_none());
    response["findings"].as_array().unwrap().clone()
}

fn slice<'a>(text: &'a str, span: &Value) -> &'a str {
    let byte = |key: &str| span[key].as_u64().unwrap() as usize;
    &text[byte("start")..byte("end")]
}

#[test]
fn an_unguarded_division_can_still_be_a_checked_theorem() {
    let text = "// λ\r\nspec q(n: Int) { divTrunc(n, 0) = 0 }\r\nproof q {\r\n    arith zero: divTrunc(n, 0) = 0 by trunc zero_quotient(n, 0)\r\n    close\r\n}";
    let checked = check_source(text);
    let rows = advice(text);
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0]["status"], "warning");
    let site = &rows[0]["locations"][0];
    assert_eq!(site["divisions"].as_array().unwrap().len(), 1);
    assert_eq!(slice(text, &site["divisions"][0]), "divTrunc(n, 0)");
    assert_eq!(checked, check_source(text));
    assert_eq!(
        serde_json::from_str::<Value>(&checked).unwrap()["checked"],
        true
    );
    let elsewhere =
        "spec fine(x: Real) { true }\nproof fine {\n    close divReal(x, 0.0) = 0.0\n    close\n}";
    assert!(advice(elsewhere).is_empty());
}

#[test]
fn statements_include_premises_and_preserve_boolean_symmetry() {
    for goal in [
        "d != 0 and remEuclid(n, d) > 0",
        "remEuclid(n, d) > 0 and d != 0",
        "d = 0 or divFloor(n, d) <= n",
        "d != 0 implies modFloor(n, d) <= n",
    ] {
        let source = format!("spec f(n: Int, d: Int) {{ {goal} }}\npostulate f");
        let rows = advice(&source);
        assert_eq!(rows[0]["status"], "guarded", "{source}\n{rows:?}");
    }
    let example = "spec perItem(total: Int, count: Int) {\n    nonneg: 0 <= total\n    show divTrunc(total, count) <= total\n}\ntodo perItem";
    assert_eq!(advice(example)[0]["status"], "warning");
    let guarded = example.replace("nonneg:", "nz: count != 0\n    nonneg:");
    assert_eq!(advice(&guarded)[0]["status"], "guarded");
}

#[test]
fn decisions_are_distinct_from_proving_each_divisor_nonzero() {
    let s = "spec a(x: Real) { divReal(x, 0.0) > 1.0 implies true }\npostulate a";
    assert_eq!(advice(s)[0]["status"], "decisive");
    let witness = "spec b { exists d: Int. divTrunc(d, d) = 1 }\ntodo b";
    assert_eq!(advice(witness)[0]["status"], "decisive");
    let dependent = witness.replace("divTrunc(d, d) = 1", "d = 0 and divTrunc(1, d) = 0");
    assert_eq!(advice(&dependent)[0]["status"], "warning");
}

#[test]
fn nested_real_domains_and_hidden_definition_origins_are_retained() {
    let source = "def reciprocal(x: Real) -> Real {
    reciprocal(x) = divReal(1.0, divReal(x, 2.0))
}
spec hidden(x: Real) { reciprocal(x) = reciprocal(x) }
postulate hidden";
    let rows = advice(source);
    assert_eq!(rows.len(), 2, "{rows:?}");
    for row in rows {
        assert_eq!(row["status"], "warning", "{row}");
        let origin = row["locations"].as_array().unwrap().last().unwrap();
        assert_eq!(
            slice(source, &origin["divisions"][0]),
            "divReal(1.0, divReal(x, 2.0))"
        );
        assert_eq!(slice(source, &origin["divisions"][1]), "divReal(x, 2.0)");
    }
}

#[test]
fn type_errors_and_raw_captures_never_receive_a_pass() {
    for (text, status) in [
        (
            "spec q(x: Int) { divReal(x, 0.0) = 0.0 }\ntodo q",
            "unavailable",
        ),
        (
            "spec {\n    divEuclid(1, 0) = 0\n    show false\n}\n",
            "not-checked",
        ),
    ] {
        let report: Value = serde_json::from_str(&definedness_source(text)).unwrap();
        assert_eq!(report["status"], status, "{report}");
        assert!(report.get("checked").is_none());
    }
}

#[test]
fn source_order_and_definition_clauses_survive_scheduling() {
    let source = "spec first(n: Int) { divEuclid(n, 0) = 0 }
proof first { close }
function hidden(Int) -> Int
spec hidden_eq(n: Int) { hidden(n) = divFloor(1, n) }
defined hidden by hidden_eq
spec last(n: Int) { hidden(n) = n }
postulate last";
    let items = advice(source);
    assert_eq!(items.len(), 3, "{items:?}");
    assert_eq!(items[0]["name"], "first");
    assert_eq!(items[1]["name"], "hidden");
    assert_eq!(items[2]["name"], "last");
    for row in &items[1..] {
        let origin = row["locations"].as_array().unwrap().last().unwrap();
        assert_eq!(slice(source, &origin["divisions"][0]), "divFloor(1, n)");
    }
}

#[test]
fn a_definition_needs_neither_a_spec_nor_a_well_elaborated_proof_to_get_advice() {
    let def = "def halve(x: Int, d: Int) -> Int {
    halve(x, d) = divTrunc(x, d)
}";
    let findings = advice(def);
    assert_eq!(findings[0]["status"], "warning");
    let bad =
        format!("{def}\nspec other {{ true }}\nproof other {{\n    use halve(1)\n    close\n}}");
    assert_eq!(advice(&bad), findings);
    for text in [def, &bad] {
        let reply: Value = serde_json::from_str(&check_source(text)).unwrap();
        assert_eq!(reply["checked"], false);
    }
}

#[test]
fn a_failed_sufficient_test_never_claims_a_counterexample() {
    for goal in [
        "n > 0 implies divTrunc(1, n + 1) = 0",
        "exists d: Int. d = 2 and divTrunc(d, d) = 1",
        "divTrunc(1, 0) = 0",
    ] {
        let rows = advice(&format!("spec test(n: Int) {{ {goal} }}\ntodo test"));
        assert_eq!(rows[0]["status"], "warning");
        assert_eq!(rows[0]["assessment"], "inconclusive");
        assert!(rows[0]["reason"].as_str().unwrap().contains("inconclusive"));
    }
}
