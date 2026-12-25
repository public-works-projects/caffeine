#![forbid(unsafe_code)]
use caffeine_steps::check_source;
use serde_json::{Value, json};

const BOTH: &str = include_str!("../../examples/steps/twop.caf");
const OPEN: &str = include_str!("../../examples/steps/twop.open.caf");
const X: &str = "    X(a) by px(a)\n";
const R: &str = "    R(a) by fin(a)\n";

fn at(src: &str, offset: usize) -> Value {
    serde_json::from_str(&check_source(src, offset)).unwrap()
}
fn check(src: &str) -> Value {
    at(src, src.rfind("close").unwrap())
}
fn once() -> String {
    BOTH.replace("    assume Q(a)\n    assume P(a)", "    assume Q(a)")
}

#[test]
fn both_paths_point_to_the_same_checked_row_in_either_line_order() {
    let late = BOTH.replace(X, "").replace(R, &format!("{X}{R}"));
    for src in [BOTH, &late] {
        let doc = check(src);
        assert_eq!(doc["checked"], true, "{doc}");
        let tree = &doc["scope"]["tree"];
        assert_eq!(tree["scopes"].as_array().unwrap().len(), 5);
        let facts = tree["facts"].as_array().unwrap();
        assert_eq!(facts.len(), 6);
        assert_eq!(facts[5]["formula"], "R(a)");
        let goals = tree["goals"].as_array().unwrap();
        assert_eq!(goals.len(), 2);
        for g in goals {
            assert_eq!(g["witnesses"], json!([5]));
            assert_eq!(g["met"], true);
        }
        assert_ne!(goals[0]["scope"], goals[1]["scope"]);
    }
    let doc = check(BOTH);
    let g = &doc["scope"]["tree"]["goals"][1];
    assert_eq!(g["bindings"], json!([[0, 4], [3, 2]]));
    assert_eq!(g["support"], json!([2, 4]));
    assert_eq!(g["discharged"], json!([]));
}

#[test]
fn missing_second_opening_can_discharge_one_real_input_only() {
    let src = once();
    let doc = check(&src);
    assert_eq!(doc["checked"], true, "{doc}");
    let tree = &doc["scope"]["tree"];
    assert_eq!(tree["scopes"].as_array().unwrap().len(), 4);
    let g = &tree["goals"][0];
    assert_eq!(g["formula"], "P(a) implies R(a)");
    assert_eq!(g["witnesses"], json!([3, 4, 0, 3]));
    assert_eq!(g["bindings"], json!([[3, 2]]));
    assert_eq!(g["discharged"], json!([0, 3]));
    assert_eq!(g["support"], json!([2]));
    assert_eq!(
        src.replace("(Q(a) implies (P(a) implies R(a)))", "(Q(a) implies R(a))"),
        OPEN
    );
    assert_eq!(check(OPEN)["status"], "open");
    assert_eq!(check(&src.replace(R, ""))["checked"], false);
    assert_eq!(
        check(&src.replace("(Q(a) implies (P(a) implies R(a)))", "(P(a) implies R(a))"))["checked"],
        false
    );
}

#[test]
fn no_future_path_or_result_at_the_cursor() {
    let before = at(BOTH, BOTH.rfind("assume P(a)").unwrap());
    let tree = &before["scope"]["tree"];
    assert_eq!(tree["scopes"].as_array().unwrap().len(), 4);
    assert_eq!(tree["facts"].as_array().unwrap().len(), 4);
    for g in tree["goals"].as_array().unwrap() {
        assert_eq!(g["met"], false);
        assert_eq!(g["bindings"], json!([]));
    }
    let earlier = at(BOTH, BOTH.find(R).unwrap());
    for g in earlier["scope"]["tree"]["goals"].as_array().unwrap() {
        assert_eq!(g["witnesses"], json!([]));
    }
}

#[test]
fn a_shared_input_is_rebound_before_another_step_or_discharge() {
    // The second branch alone has S. X must still depend on its own P
    // after crossing to this branch. A third, S-only branch cannot use Y.
    let src = "predicate P() predicate S() predicate X() predicate Y()
        postulate spec px { P() implies X() }
        postulate spec join { X() and S() implies Y() }
        spec t { (P() implies X()) and (S() implies (P() implies Y())) }
        proof t {
            assume P()
            X() by px()
            assume S()
            assume P()
            Y() by join()
            close }";
    let doc = check(src);
    assert_eq!(doc["checked"], true, "{doc}");
    let row = &doc["scope"]["tree"]["facts"][4];
    assert_eq!(row["bindings"], json!([[0, 3]]));
    assert_eq!(row["support"], json!([2, 3]));
    for extra in ["S() implies Y()", "P() implies Y()", "Y()"] {
        let bad = src.replace("Y())) }", &format!("Y())) and ({extra}) }}"));
        assert_eq!(check(&bad)["status"], "open", "{bad}");
    }
}

#[test]
fn keys_match_typed_assumptions_without_using_a_proved_fact_as_an_opening() {
    let equivalent = BOTH
        .replace(
            "(Q(a) implies (P(a) implies R(a)))",
            "(Q(a) implies (not not P(a) implies R(a)))",
        )
        .replace(
            "assume Q(a)\n    assume P(a)",
            "assume Q(a)\n    assume not not P(a)",
        );
    assert_eq!(check(&equivalent)["checked"], true);
    let wrong = BOTH
        .replace("spec both(a: T)", "spec both(a: T, b: T)")
        .replace(
            "(Q(a) implies (P(a) implies R(a)))",
            "(Q(a) implies (P(b) implies R(a)))",
        )
        .replace(
            "assume Q(a)\n    assume P(a)",
            "assume Q(a)\n    assume P(b)",
        );
    assert_eq!(check(&wrong)["status"], "open");
    let seed = OPEN
        .replace("spec both", "postulate spec seed(x:T) { P(x) }\nspec both")
        .replace("close", "P(a) by seed(a)\n    close");
    // The proved P(a) opens nothing, but `close` can use it.
    let seed = check(&seed);
    assert_eq!(seed["checked"], true, "{seed}");
    assert_eq!(seed["scope"]["tree"]["scopes"].as_array().unwrap().len(), 4);
}

#[test]
fn unrelated_branch_numbers_do_not_advance_an_opened_chain() {
    let src = "predicate A() predicate B() predicate R() predicate T()
        postulate spec done { T() }
        postulate spec chain { A() implies (B() implies R()) }
        spec t { (A() implies T()) and (B() implies (A() implies R())) }
        proof t {
            T() by done()
            assume A()
            assume B()
            assume A()
            A() implies (B() implies R()) by chain()
            close }";
    // The third opening leaves no row R. `close` finds it all the same.
    let reply = check(src);
    assert_eq!(reply["checked"], true, "{reply}");
    let rows = reply["scope"]["tree"]["facts"].as_array().unwrap();
    assert!(!rows.iter().any(|f| f["formula"] == "R"));
    let explicit = src.replace("close", "R() by B() implies R()\nclose");
    assert_eq!(check(&explicit)["checked"], true);
}

#[test]
fn reverse_application_checks_dependency_after_binding_to_the_child() {
    let src = "predicate P() predicate X() predicate R()
        postulate spec seed { P() }
        postulate spec step { P() and X() implies R() }
        spec t { (P() implies (X() implies R())) and (X() implies (P() implies R())) }
        proof t {
            assume P()
            assume X()
            assume P()
            R() by step()
            P() by seed()
            R() by P()
            close }";
    let doc = check(src);
    assert_eq!(doc["checked"], true, "{doc}");
    let row = &doc["scope"]["tree"]["facts"][6];
    assert_eq!(row["reading"], "wide");
    assert_eq!(row["support"], json!([1]));
    assert_eq!(row["discharged"], json!([0, 2]));
    assert_eq!(row["bindings"], json!([[2, 1]]));
    let inherited = src
        .replace(
            "spec t {",
            "postulate spec known { X() implies R() } spec t {",
        )
        .replace("P() by seed()", "P() by seed()\nR() by known()");
    let doc = check(&inherited);
    assert_eq!(doc["checked"], true, "{doc}");
    assert_eq!(
        doc["scope"]["tree"]["facts"][7]["partners"],
        json!([[1], [2], [4, 0, 2]])
    );
}

#[test]
fn each_case_discharges_its_own_opening_even_when_the_key_is_repeated() {
    let src = "predicate A() predicate F()
        postulate spec split { A() or not not A() }
        postulate spec body { A() implies F() }
        spec t { F() }
        proof t {
            A() or not not A() by split()
            A() implies F() by body()
            assume A()
            F() by A() or not not A()
            close }";
    let doc = check(src);
    assert_eq!(doc["checked"], true, "{doc}");
    let row = &doc["scope"]["tree"]["facts"][4];
    assert_eq!(row["reading"], "cover");
    assert_eq!(row["discharged"], json!([2]));
    assert_eq!(row["support"], json!([]));
}

#[test]
fn separate_premises_retain_distinct_discharges_of_one_label() {
    let src = "predicate X() predicate Y() predicate P() predicate R() predicate S() predicate T()
        postulate spec left { X() implies (P() implies R()) }
        postulate spec right { Y() implies (P() implies S()) }
        postulate spec join { X() and Y() and (not P() or R()) and (not P() or S()) implies T() }
        spec t { (X() implies (P() implies R())) and (X() implies (Y() implies T())) and (Y() implies (P() implies S())) }
        proof t {
            assume X()
            assume Y()
            assume P()
            R() by left()
            S() by right()
            T() by join()
            close }";
    let doc = check(src);
    assert_eq!(doc["checked"], true, "{doc}");
    let rows = doc["scope"]["tree"]["facts"].as_array().unwrap();
    let t = rows.last().unwrap();
    let p: Vec<_> = rows
        .iter()
        .filter(|r| r["formula"] == "P")
        .map(|r| r["id"].clone())
        .collect();
    assert_eq!(p.len(), 2);
    assert_eq!(t["discharged"], json!([0, 1, p[0], p[1]]), "{t}");
    assert_eq!(t["conditional_inputs"][0]["assumptions"], json!([0, p[0]]));
    assert_eq!(t["conditional_inputs"][1]["assumptions"], json!([1, p[1]]));
    assert_eq!(t["support"], json!([0, 2]));
}
