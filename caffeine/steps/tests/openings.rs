#![forbid(unsafe_code)]
//! What is supposed opens every row that waits for it, whichever of the two
//! comes first and however the supposition is put together.
use caffeine_steps::{check_source, record_source};
use serde_json::Value;

const NAMES: &str = "predicate A predicate B predicate C predicate Q predicate R\n\
    postulate spec split { Q implies (A or B or C) }\n\
    postulate spec ar { A implies R }\npostulate spec aq { (A and Q) implies R }\n\
    postulate spec ra { R implies B }\npostulate spec a { A }\n";

fn reply(goal: &str, proof: &str) -> Value {
    let src = format!("{NAMES}spec t {{ {goal} }}\nproof t {{\n{proof}\nclose\n}}\n");
    let doc: Value = serde_json::from_str(&check_source(&src, 0)).unwrap();
    assert_eq!(doc["checked"], record_source(&src).is_ok(), "{proof}");
    doc
}

fn checks(goal: &str, proof: &str) {
    let doc = reply(goal, proof);
    assert_eq!(doc["checked"], true, "{proof}\n{}", doc["error"]);
}

fn refused(goal: &str, proof: &str, told: &str) {
    let doc = reply(goal, proof);
    assert_eq!(doc["error"]["message"], told, "{proof}");
}

#[test]
fn a_part_of_an_and_opens_the_cases_of_a_row() {
    let row = "Q implies (A or B or C) by split\n";
    let end = "if A {\nR by ar\n}\nR or C by A or B or C";
    let goal = "(Q and not B) implies (R or C)";
    checks(goal, &format!("{row}assume Q and not B\n{end}"));
    checks(goal, &format!("assume Q and not B\n{row}{end}"));
    // The cases on a line of their own, or no line at all.
    let own = "A or B or C by Q\n";
    checks(goal, &format!("{row}assume Q and not B\n{own}{end}"));
    checks(
        goal,
        &format!("{row}assume Q and not B\nif A {{\nR by ar\n}}"),
    );
    checks(
        "(Q and not B) implies R or C",
        &format!("{row}if Q and not B {{\n{end}\n}}"),
    );
}

#[test]
fn the_order_of_a_row_and_a_supposition_does_not_matter() {
    let (rule, last) = ("A implies R by ar\n", "R implies B by ra\nB by R");
    for held in ["A", "A and Q", "Q and (A and C)"] {
        let goal = format!("({held}) implies B");
        for proof in [
            format!("{rule}assume {held}\n{last}"),
            format!("assume {held}\n{rule}{last}"),
            format!("{rule}if {held} {{\n{last}\n}}"),
            format!("if {held} {{\n{rule}{last}\n}}"),
        ] {
            checks(&goal, &proof);
        }
    }
    checks(
        "A implies (Q implies B)",
        &format!("assume A\nassume Q\n(A and Q) implies R by aq\n{last}"),
    );
}

#[test]
fn a_condition_that_is_only_a_row_is_a_step_of_its_own() {
    let need = "Still need R before using it";
    let rest = "R implies B by ra\nB by R";
    refused("B", &format!("A by a\nA implies R by ar\n{rest}"), need);
    refused(
        "Q implies B",
        &format!("assume Q\n(A and Q) implies R by aq\n{rest}"),
        need,
    );
    // Suppositions do not form a chain either.
    refused(
        "(Q and (Q implies A) and (A implies R)) implies B",
        &format!("assume Q and (Q implies A) and (A implies R)\n{rest}"),
        need,
    );
}
