#![forbid(unsafe_code)]

use caffeine_steps::check_source;
use serde_json::Value;

const BASE: &str = r#"predicate P
predicate Q
postulate spec link { P iff Q }
spec t { P iff Q }
proof t {
    P iff Q by link
    unpack P iff Q
    close
}
"#;

fn check(source: &str, status: &str) -> Value {
    let r: Value =
        serde_json::from_str(&check_source(source, source.rfind("close").unwrap())).unwrap();
    assert_eq!(r["status"], status, "{source}\n{r}");
    r
}

fn rows(r: &Value) -> &[Value] {
    r["scope"]["tree"]["facts"].as_array().unwrap()
}

#[test]
fn left_operand_selects_both_heads_and_one_actual_source() {
    for (a, b) in [("P", "Q"), ("Q", "P")] {
        let cmd = format!("unpack {a} iff {b}");
        let src = BASE.replace("unpack P iff Q", &cmd);
        let r = check(&src, "checked");
        let facts = rows(&r);
        assert_eq!(facts.len(), 3);
        assert_eq!(facts[1]["formula"], format!("{a} implies {b}"));
        assert_eq!(facts[2]["formula"], format!("not {a} implies not {b}"));
        for row in &facts[1..] {
            assert_eq!(row["reason_kind"], "unpack");
            assert!(row.get("reason_span").is_none());
            assert_eq!(row["span"]["start"], src.find(&cmd).unwrap());
            assert_eq!(row["span"]["end"], src.find(&cmd).unwrap() + cmd.len());
            assert_eq!(row["sources"], serde_json::json!([0]));
            assert_eq!(row["cited"], serde_json::json!([0]));
            assert_eq!(row["gray"], false);
        }
        let p = r["scope"]["tree"]["placements"].as_array().unwrap();
        assert_eq!(p[1]["facts"], serde_json::json!([1, 2]));
    }
}

#[test]
fn only_a_prior_whole_iff_counts() {
    for (src, status, diagnostic) in [
        (
            BASE.replace("    P iff Q by link\n", ""),
            "open",
            "establish",
        ),
        (
            BASE.replace("unpack P iff Q", "unpack P iff Q by link"),
            "invalid",
            "takes no",
        ),
        (
            BASE.replace("unpack P iff Q", "unpack P implies Q"),
            "invalid",
            "iff",
        ),
        (
            BASE.replace("    P iff Q by link", "    if P { P iff Q by link }"),
            "open",
            "establish",
        ),
        (
            BASE.replace(
                "P iff Q by link",
                "P implies Q by link\n    Q implies P by link",
            ),
            "open",
            "establish",
        ),
        (
            BASE.replace("link { P iff Q }", "link { P implies (P iff Q) }")
                .replace("P iff Q by link", "P implies (P iff Q) by link"),
            "open",
            "establish",
        ),
    ] {
        let r = check(&src, status);
        assert!(
            r["error"]["message"].as_str().unwrap().contains(diagnostic),
            "{r}"
        );
        assert!(!rows(&r).iter().any(|f| f["reason_kind"] == "unpack"));
    }
}

#[test]
fn ada_without_any_block_and_gray_only_when_trivial_by_itself() {
    let src = r#"predicate Ada
predicate Bo
postulate spec adaSays { Ada iff (not Ada or not Bo) }
spec island { Ada and not Bo }
proof island {
    Ada iff (not Ada or not Bo) by adaSays
    unpack Ada iff (not Ada or not Bo)
    Ada by not Ada implies not (not Ada or not Bo)
    not Bo by Ada implies (not Ada or not Bo)
    close
}
"#;
    check(src, "checked");
    let r = check(&BASE.replace("P iff Q", "P iff (P and Q)"), "checked");
    assert_eq!(rows(&r)[1]["gray"], false);
    assert_eq!(rows(&r)[2]["gray"], true);
    assert_eq!(rows(&r)[2]["formula"], "not P implies not (P and Q)");
}

#[test]
fn preserve_negation_and_open_only_one_layer_under_a_condition() {
    let src = r#"predicate P
predicate Q
predicate A
postulate spec law { A implies (not P iff (P iff Q)) }
spec t { A implies (not P iff (P iff Q)) }
proof t {
    A implies (not P iff (P iff Q)) by law
    if A {
        unpack not P iff (P iff Q)
    }
    close
}
"#;
    let r = check(src, "checked");
    let f = rows(&r);
    assert_eq!(f.len(), 5);
    assert_eq!(f[4]["formula"], "not not P implies not (P iff Q)");
    assert_eq!(f[4]["support"], serde_json::json!([1]));
    assert_eq!(f[4]["sources"], serde_json::json!([2]));
    assert_eq!(f[4]["can_unrestrict"], false);
}

#[test]
fn explicit_pair_can_open_on_both_signs_in_arms_and_flat_paths() {
    for lines in ["if P {} else {}", "assume P\n    assume not P"] {
        let r = check(
            &BASE.replace("    close", &format!("    {lines}\n    close")),
            "checked",
        );
        for (source, output) in [(1, "Q"), (2, "not Q")] {
            assert!(
                rows(&r)
                    .iter()
                    .any(|f| f["implication"] == source && f["formula"] == output),
                "{r}"
            );
        }
    }
}

#[test]
fn cursor_sees_both_or_neither_and_keyword_is_reserved() {
    let start = BASE.find("unpack").unwrap();
    let end = start + "unpack P iff Q".len();
    for (offset, expected) in [(start, 1), (end - 1, 1), (end, 3)] {
        let r: Value = serde_json::from_str(&check_source(BASE, offset)).unwrap();
        assert_eq!(rows(&r).len(), expected);
        assert_eq!(r["checked"], true);
    }
    check(&BASE.replace("predicate P", "predicate unpack"), "invalid");
    let r = check(&BASE.replace("unpack P iff Q", "unpack unknown"), "invalid");
    assert!(r["error"]["message"].as_str().unwrap().contains("iff"));
}
