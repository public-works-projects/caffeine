#![forbid(unsafe_code)]
//! What a reply says of a lifted row, and of a block that was not needed.
use caffeine_steps::check_source;
use serde_json::{Value, json};

const NAMES: &str = "predicate A predicate B predicate Q predicate R\n\
    postulate spec r { R }\npostulate spec q { Q }\n\
    postulate spec ar { A implies R }\npostulate spec br { B implies R }\n\
    postulate spec nra { not R implies A }\n";

fn last(goal: &str, proof: &str) -> Value {
    let src = format!("{NAMES}spec t {{ {goal} }}\nproof t {{\n{proof}\nclose\n}}\n");
    let doc = check_source(&src, src.rfind("close").unwrap());
    let doc: Value = serde_json::from_str(&doc).unwrap();
    assert_eq!(doc["checked"], true, "{proof}\n{}", doc["error"]);
    let facts = doc["scope"]["tree"]["facts"].as_array().unwrap();
    facts.last().unwrap().clone()
}

fn warnings(proof: &str) -> Vec<Value> {
    let row = last("R", proof);
    let notices = row["notices"].as_array().unwrap().iter();
    let idle = notices.filter(|notice| notice["code"] == "vacuous_cover");
    idle.map(|notice| notice["message"].clone()).collect()
}

#[test]
fn a_lifted_row_names_the_rule_it_rests_on() {
    // Inside, `ar` is met by the brace. Outside, by the row above it.
    let row = last(
        "R",
        "not R implies A by nra\nif A {\nR by ar\nunrestrict R\n}",
    );
    assert_eq!(row["reading"], "unrestrict");
    assert_eq!(row["rule"], "ar");
    let inputs = row["inputs"].as_array().unwrap();
    assert_eq!(inputs.last().unwrap()["kind"], "rule");
}

#[test]
fn a_row_that_never_used_its_brace_is_enough_by_itself() {
    let row = last("R", "if B {\nR by r\nunrestrict R\n}");
    assert_eq!(row["reading"], "unrestrict");
    assert_eq!(row["rule"], Value::Null);
}

#[test]
fn a_block_that_was_not_needed_is_noted() {
    let both = json!("Both cases use the earlier proof of R. Neither assumption is needed.");
    for arms in [
        "if A {\n} else {\n}\nR by lem(A)",
        "if A {\nQ by q\n} else {\nQ by q\n}\nR by A or not A",
        "if A {\nR by r\n} else {\nR by R\n}\nR by lem(A)",
        "cases {\nA {\n}\nnot A {\n}\n}\nR by A or (not A and not A)",
    ] {
        assert_eq!(
            warnings(&format!("R by r\n{arms}")),
            std::slice::from_ref(&both),
            "{arms}"
        );
    }
    let three = "R by r\ncases {\nA {\n}\nB {\n}\nelse {\n}\n}\n\
        R by A or (not A and B) or (not A and not B)";
    let all = json!("All cases use the earlier proof of R. No assumption is needed.");
    assert_eq!(warnings(three), [all]);
}

#[test]
fn a_block_with_an_arm_that_uses_its_case_is_not() {
    let used = "if A {\nR by ar\n} else {\n}\nR by lem(A)";
    assert_eq!(warnings(&format!("R by r\n{used}")), [Value::Null; 0]);
}
