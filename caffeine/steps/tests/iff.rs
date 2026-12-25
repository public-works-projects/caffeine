#![forbid(unsafe_code)]

use caffeine_steps::check_source;
use serde_json::{Value, json};

const FILE: &str = include_str!("../../examples/steps/iff.caf");
const ATOMS: &str = "predicate P() predicate Q() predicate R() predicate S()";

fn at(source: &str, needle: &str) -> Value {
    serde_json::from_str(&check_source(source, source.find(needle).unwrap())).unwrap()
}

fn show(source: &str) -> Value {
    serde_json::from_str(&check_source(source, source.rfind("close").unwrap())).unwrap()
}

#[test]
fn two_exact_direction_goals_close_together_but_have_separate_openings() {
    let before = at(FILE, "assume P()");
    let scope = &before["scope"];
    assert_eq!(scope["goal"], "P iff Q");
    let goals = scope["tree"]["goals"].as_array().unwrap();
    assert_eq!(goals.len(), 2);
    assert_eq!(goals[0]["formula"], "P implies Q");
    assert_eq!(goals[1]["formula"], "Q implies P");
    let before_close = at(FILE, "close");
    let tree = &before_close["scope"]["tree"];
    assert_eq!(tree["goals"][0]["scope"], 1);
    assert_eq!(tree["goals"][1]["scope"], 2);
    assert_eq!(tree["goals"][0]["met"], true);
    assert_eq!(tree["goals"][1]["met"], true);
    assert_eq!(before_close["status"], "checked");
    let broken = FILE.replace("assume Q()\n    P() by backward()", "");
    assert_eq!(show(&broken)["status"], "open");
    assert!(
        show(&broken)["error"]["message"]
            .as_str()
            .unwrap()
            .contains("Q implies P")
    );
}

#[test]
fn both_internal_directions_cite_the_single_whole_equivalence() {
    let source = format!(
        "{ATOMS}
postulate spec pair {{ P() iff Q() }} postulate spec seed {{ P() }}
spec trial {{ P() and Q() }} proof trial {{
   P() iff Q() by pair()
   P() by seed()
   Q() by P() implies Q()
   P() by Q() implies P()
   close }}"
    );
    let reply = show(&source);
    assert_eq!(reply["status"], "checked", "{reply}");
    let tree = &reply["scope"]["tree"];
    let facts = tree["facts"].as_array().unwrap();
    assert_eq!(facts.len(), 4);
    assert_eq!(facts[0]["formula"], "P iff Q");
    assert_eq!(facts[2]["reading"], "wide");
    assert_eq!(facts[2]["cited"], json!([0]));
    assert_eq!(facts[2]["partners"], json!([[1]]));
    assert_eq!(facts[3]["cited"], json!([0]));
    assert_eq!(facts[3]["partners"], json!([[2]]));
    assert_eq!(reply["scope"]["facts"].as_array().unwrap().len(), 4);
    assert_eq!(tree["placements"][0]["facts"], json!([0]));
    assert_eq!(reply["specs"][0]["postulates"], json!(["pair", "seed"]));
}

#[test]
fn either_iff_direction_can_be_opened_after_a_whole_fact() {
    for (head, tail) in [
        ("P", "Q"),
        ("Q", "P"),
        ("not P", "not Q"),
        ("not Q", "not P"),
    ] {
        let source = format!(
            "{ATOMS}
postulate spec pair {{ P() iff Q() }}
spec trial {{ S }} proof trial {{
   P() iff Q() by pair()
   assume {head}
   close }}"
        );
        // A separate goal must be established before close. The premise
        // is licensed by the actual iff, and neither direction is a row.
        let reply = show(&source);
        assert_eq!(reply["status"], "open", "{reply}");
        let tree = &reply["scope"]["tree"];
        let opened = &tree["facts"][2];
        assert_eq!(opened["formula"], tail);
        assert_eq!(opened["reason_kind"], "opened");
        assert_eq!(opened["support"], json!([1]));
        assert_eq!(opened["implication"], 0);
        assert_eq!(opened["assumption"], 1);
        assert_eq!(opened["sources"], json!([0, 1]));
        assert_eq!(opened["inputs"][0]["kind"], "equivalence");
        assert!(tree["facts"][0]["folded_into"].is_null());
    }
}

#[test]
fn opening_a_signed_iff_cancels_the_other_sides_negation() {
    let source = format!(
        "{ATOMS}
        postulate spec pair {{ P iff not Q }}
        spec trial {{ not P implies Q }} proof trial {{
           P iff not Q by pair
           assume not P
           close }}"
    );
    let checked = show(&source);
    assert_eq!(checked["status"], "checked", "{checked}");
    let facts = checked["scope"]["tree"]["facts"].as_array().unwrap();
    assert_eq!(facts.len(), 3);
    assert_eq!(facts[2]["formula"], "Q");
    assert_eq!(facts[2]["sources"], json!([0, 1]));
}

#[test]
fn nested_equivalence_keeps_the_flat_conditional_detour() {
    // Formerly needed one of the projected implication rows for the
    // tautological piece of the nested iff to participate in Wide.
    let source = "predicate A predicate B predicate C
        postulate spec nested { (B iff C) iff ((A and not A) iff (B or not C)) }
        postulate spec addA { (B or A) implies A }
        spec trial { A and B } proof trial {
           (B iff C) iff ((A and not A) iff (B or not C)) by nested
           (B or A) implies A by addA
           A and B by (B or A) implies A
           close }";
    let result = show(source);
    assert_eq!(result["status"], "checked", "{result}");
    let facts = result["scope"]["tree"]["facts"].as_array().unwrap();
    assert!(
        facts
            .iter()
            .all(|fact| fact["reason_kind"] != "iff_direction")
    );
    assert_eq!(facts[2]["cited"], json!([1]));
    assert_eq!(facts[2]["partners"], json!([[0]]));
}

#[test]
fn replacement_is_scoped_and_reports_its_two_actual_inputs() {
    let good = show(FILE);
    let tree = &good["scope"]["tree"];
    let result = tree["facts"].as_array().unwrap().last().unwrap();
    assert_eq!(result["formula"], "Q or R");
    assert_eq!(result["reason_kind"], "wide");
    assert_eq!(result["sources"], json!([0, 1]));
    assert_eq!(result["inputs"][1]["kind"], "premise");
    assert_eq!(
        good["specs"][1]["postulates"],
        json!(["backward", "either", "forward"])
    );
    let source = format!(
        "{ATOMS}
postulate spec relation {{ R() implies (P() iff Q()) }}
postulate spec seed {{ S() implies P() }}
spec trial {{ (R() implies Q()) and (S() implies Q()) }} proof trial {{
   assume R()
   assume S()
   P() iff Q() by relation()
   P() by seed()
   Q() by P() iff Q()
   close }}"
    );
    let broken = show(&source);
    assert_eq!(broken["status"], "open", "{broken}");
    assert_eq!(
        broken["error"]["span"]["start"],
        source.find("Q() by P() iff Q()").unwrap()
    );
    assert!(
        broken["scope"]["tree"]["facts"]
            .as_array()
            .unwrap()
            .iter()
            .all(|row| row["formula"] != "Q")
    );
}

#[test]
fn an_unopened_contained_equivalence_does_not_license_projection() {
    for (fact, cite) in [
        ("R() implies (P() iff Q())", "Q() by P() implies Q()"),
        ("R() or (P() iff Q())", "Q() by P() iff Q()"),
        ("P() iff (Q() iff S())", "S() by Q() implies S()"),
    ] {
        let source = format!(
            "{ATOMS}
postulate spec wrapped {{ {fact} }}
spec trial {{ Q() }} proof trial {{
   {fact} by wrapped()
   {cite}
   close }}"
        );
        let reply = show(&source);
        assert_eq!(reply["status"], "open", "{reply}");
        assert!(
            reply["error"]["message"]
                .as_str()
                .unwrap()
                .starts_with("Still need")
        );
    }
}

#[test]
fn a_direction_goal_cannot_itself_be_cited_as_a_fact() {
    let source = format!(
        "{ATOMS}
spec trial {{ P() iff Q() }} proof trial {{
   assume P()
   Q() by P() implies Q()
   close }}"
    );
    let reply = show(&source);
    assert_eq!(reply["status"], "open", "{reply}");
    assert_eq!(
        reply["error"]["message"],
        "Still need P implies Q before using it"
    );
    assert_eq!(reply["scope"]["tree"]["facts"].as_array().unwrap().len(), 1);
}

#[test]
fn an_opening_is_consumed_before_the_derived_iff_can_use_another() {
    let source = format!(
        "{ATOMS}
postulate spec late {{ R() implies (R() iff Q()) }}
spec trial {{ R() implies Q() }} proof trial {{
    R() implies (R() iff Q()) by late()
    assume R()
    close }}"
    );
    let before = show(&source);
    assert_eq!(before["status"], "checked", "{before}");
    let facts = before["scope"]["tree"]["facts"].as_array().unwrap();
    assert!(facts.iter().any(|fact| fact["formula"] == "R iff Q"));
    assert!(!facts.iter().any(|fact| fact["formula"] == "Q"));
    assert_eq!(
        show(&source.replace("close", "Q() by R() implies Q()\nclose"))["status"],
        "checked"
    );
}

#[test]
fn nested_iff_projection_is_constant_per_whole_fact() {
    let nested = (0..30).fold("Q()".to_owned(), |f, _| format!("P() iff ({f})"));
    let source = format!(
        "{ATOMS}
postulate spec seed {{ {nested} }}
spec trial {{ {nested} }} proof trial {{ {nested} by seed()\nclose }}"
    );
    let report = show(&source);
    assert_eq!(report["status"], "checked", "{report}");
    let tree = &report["scope"]["tree"];
    assert_eq!(tree["goals"].as_array().unwrap().len(), 2);
    assert_eq!(tree["facts"].as_array().unwrap().len(), 1);
    assert_eq!(tree["goals"][0]["witnesses"], json!([0]));
    assert_eq!(tree["goals"][1]["witnesses"], json!([0]));
}

#[test]
fn the_grouping_of_an_input_does_not_matter() {
    let source = format!(
        "{ATOMS}
        postulate spec eq {{ (P() and Q()) iff S() }}
        postulate spec seed {{ (P() and Q()) and R() }}
        spec t {{ S() and R() }} proof t {{
           (P() and Q()) iff S() by eq()
           (P() and Q()) and R() by seed()
           S() and R() by (P() and Q()) iff S()
           close }}"
    );
    let changed = source.replace("(P() and Q()) and R()", "P() and (Q() and R())");
    for file in [&source, &changed] {
        let doc = show(file);
        assert_eq!(doc["checked"], true, "{doc}");
        let rows = doc["scope"]["tree"]["facts"].as_array().unwrap();
        let line = rows.iter().find(|row| row["formula"] == "S and R").unwrap();
        assert_eq!(line["reading"], "wide");
        let insufficient = file
            .replace("Q()) and R()", "Q()) and S()")
            .replace("Q() and R())", "Q() and S())");
        assert_eq!(show(&insufficient)["status"], "open");
    }
}

#[test]
fn equivalence_and_input_require_independent_parent_evidence() {
    let source = format!(
        "{ATOMS}
    postulate spec eq {{ R() implies (P() iff Q()) }}
    postulate spec seed {{ S() implies P() }}
    postulate spec r {{ R() }}
    postulate spec s {{ S() }}
    spec t {{ Q() }} proof t {{
        R() implies (P() iff Q()) by eq()
        S() implies P() by seed()
        assume R()
        assume S()
        R() by r()
        S() by s()
        P() iff Q() by R() implies (P() iff Q())
        P() by S() implies P()
        Q() by P() iff Q()
        close }}"
    );
    let doc = show(&source);
    assert_eq!(doc["checked"], true, "{}", doc["error"]);
    let row = doc["scope"]["tree"]["facts"]
        .as_array()
        .unwrap()
        .last()
        .unwrap();
    assert_eq!(row["scope"], 0);
    assert_eq!(row["support"], json!([]));
    assert_eq!(row["sources"].as_array().unwrap().len(), 2);
    for seed in ["R() by r()", "S() by s()"] {
        assert_eq!(show(&source.replace(seed, ""))["status"], "open");
    }
    let skipped = "P() iff Q() by R() implies (P() iff Q())";
    // Then Q is shown under R only, and `close` supplies R itself.
    let skipped = show(&source.replace(skipped, ""));
    assert_eq!(skipped["checked"], true, "{skipped}");
    let rows = skipped["scope"]["tree"]["facts"].as_array().unwrap();
    assert!(!rows.iter().any(|f| f["formula"] == "Q" && f["scope"] == 0));
    let combined = show(&source.replace("P() by S() implies P()", ""));
    assert_eq!(combined["checked"], true, "{combined}");
    let line = combined["scope"]["tree"]["facts"]
        .as_array()
        .unwrap()
        .last()
        .unwrap();
    assert_eq!(line["reading"], "wide");
    assert_eq!(line["scope"], 0);
    assert_eq!(line["support"], json!([]));
}

// An atom written twice in a row, once inside an iff, settles without a
// choice of its value. What needs both values of D still has to be written.
#[test]
fn an_iff_reads_with_the_row_around_it() {
    let checks = |first: &str, second: &str| {
        let source = format!(
            "predicate B predicate D predicate E\npostulate spec r {{ {first} }}\n\
             postulate spec s {{ {second} }}\nspec t {{ B }}\nproof t {{\n\
             {first} by r\n{second} by s\nB by {first}\nclose\n}}\n"
        );
        let reply: serde_json::Value =
            serde_json::from_str(&caffeine_steps::check_source(&source, 0)).unwrap();
        reply["checked"] == true
    };
    let known = "not D implies (not B iff D)";
    assert!(checks(known, "D implies (D iff B)"));
    assert!(checks("(B iff D) or D", "D implies (B iff D)") == checks("D or not B", "not D or B"));
    assert!(!checks(known, "D implies (E iff B)"));
}
