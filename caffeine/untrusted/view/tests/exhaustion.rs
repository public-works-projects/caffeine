#![forbid(unsafe_code)]

use caffeine_view::check_source;
use serde_json::{Value, json};

fn check(src: &str) -> Value {
    serde_json::from_str(&check_source(src, src.rfind("done").unwrap())).unwrap()
}

fn last(doc: &Value) -> &Value {
    doc["scope"]["tree"]["facts"]
        .as_array()
        .unwrap()
        .last()
        .unwrap()
}

fn program(premises: &[&str], goal: &str, proof: &str) -> String {
    let mut src = String::from(
        "predicate A() predicate B() predicate C() predicate D() predicate F() predicate K() predicate X()\n",
    );
    let mut prefix = String::new();
    for (i, f) in premises.iter().enumerate() {
        src += &format!("postulate spec r{i} {{ {f} }}\n");
        prefix += &format!("{f} by r{i}()\n");
    }
    src + &format!("spec t {{ {goal} }} proof t {{\n{prefix}{proof}\ndone }}")
}

const REN: [&str; 3] = [
    "A() implies C()",
    "(not A() and B()) implies C()",
    "(not A() and not B()) implies C()",
];
const CASES: &str = "C() by A() or (not A() and B()) or (not A() and not B())";

#[test]
fn the_author_can_supply_a_partition_without_publishing_a_split() {
    let doc = check(&program(&REN, "C()", CASES));
    assert_eq!(doc["checked"], true, "{doc}");
    assert_eq!(doc["scope"]["tree"]["facts"].as_array().unwrap().len(), 4);
    assert_eq!(last(&doc)["reading"], "wide");
    assert_eq!(last(&doc)["cited"], json!([]));
    assert_eq!(last(&doc)["partners"], json!([[0], [1], [2]]));
    assert_eq!(last(&doc)["discharged"], json!([]));
    let absent = check(&program(&REN[..2], "C()", CASES));
    assert_eq!(absent["status"], "open");
    assert!(
        absent["error"]["message"]
            .as_str()
            .unwrap()
            .contains("under not A and not B")
    );
    let incomplete = check(&program(&REN, "C()", "C() by A() or (not A() and B())"));
    assert_eq!(incomplete["status"], "open");
    assert!(
        incomplete["error"]["message"]
            .as_str()
            .unwrap()
            .contains("covers every case")
    );
}

const PRODUCT: &str = "F() by (A() and C()) or (A() and D()) or (B() and C()) or (B() and D())";
const ARMS: [&str; 4] = [
    "(A() and C()) implies F()",
    "(A() and D()) implies F()",
    "(B() and C()) implies F()",
    "(B() and D()) implies F()",
];

#[test]
fn the_product_needs_both_factors_and_every_conditional() {
    let mut premises = vec!["A() or B()", "C() or D()"];
    premises.extend(ARMS);
    let doc = check(&program(&premises, "F()", PRODUCT));
    assert_eq!(doc["checked"], true, "{doc}");
    assert_eq!(last(&doc)["cited"], json!([0, 1]));
    assert_eq!(last(&doc)["partners"], json!([[2], [3], [4], [5]]));
    for i in 0..premises.len() {
        let mut missing = premises.clone();
        missing.remove(i);
        let doc = check(&program(&missing, "F()", PRODUCT));
        assert_eq!(doc["status"], "open", "omission {i}: {doc}");
    }
    assert_eq!(
        check(&program(&premises, "F()", "F() by A() or B()"))["status"],
        "open"
    );
    // A new, unstated derivation under A and C would require a separate line.
    premises[2] = "(A() and C()) implies X()";
    premises.push("X() implies F()");
    assert_eq!(check(&program(&premises, "F()", PRODUCT))["status"], "open");
}

#[test]
fn a_factor_local_to_an_opening_cannot_prove_the_parent_goal() {
    let mut premises = vec!["K() implies (A() or B())", "C() or D()"];
    premises.extend(ARMS);
    let lines = format!("assume K()\n{PRODUCT}");
    let doc = check(&program(&premises, "K() implies F()", &lines));
    assert_eq!(doc["checked"], true, "{doc}");
    assert_eq!(last(&doc)["scope"], 1);
    assert_eq!(last(&doc)["support"], json!([6]));
    assert!(last(&doc)["cited"].as_array().unwrap().contains(&json!(1)));
    let open = check(&program(&premises, "F()", &lines));
    assert_eq!(open["status"], "open", "{open}");
    assert_eq!(last(&open)["support"], json!([6]));
}

#[test]
fn exhaustion_does_not_borrow_an_unrelated_conflict_or_guess_a_split() {
    for extra in [
        vec!["false"],
        vec!["X()", "not X()"],
        vec![
            "(C() and D()) implies A()",
            "(C() and not D()) implies A()",
            "(not C() and D()) implies A()",
            "(not C() and not D()) implies A()",
        ],
    ] {
        let mut rows = vec!["A() implies F()", "B() implies F()"];
        rows.extend(extra);
        let doc = check(&program(&rows, "F()", "F() by A() or B()"));
        assert_eq!(doc["status"], "open", "{doc}");
        assert!(
            doc["error"]["message"]
                .as_str()
                .unwrap()
                .contains("split the proof explicitly")
        );
    }
    let empty = check(&program(
        &[],
        "B() or not B()",
        "B() or not B() by A() or not A()",
    ));
    assert_eq!(empty["status"], "open");
}

#[test]
fn a_case_that_gives_the_goal_by_form_does_not_mask_the_missing_case() {
    for proof in [
        "if A { A by A }\nif not A { not A by not A }\nA by lem(A)",
        "if A {} else {}\nA by lem(A)",
        "A by A or not A",
        "A by not A or A",
        "A by (A and B) or (A and not B) or not A",
    ] {
        let src = program(&[], "A", proof);
        let doc = check(&src);
        assert_eq!(doc["status"], "open", "{doc}");
        assert_eq!(doc["error"]["span"]["start"], src.rfind("A by ").unwrap());
        assert_eq!(
            doc["error"]["message"],
            "The cases cover all possibilities. Still need A under not A."
        );
    }
    let doc = check(&program(&[], "A or B", "A or B by lem(A)"));
    assert_eq!(
        doc["error"]["message"],
        "The cases cover all possibilities. Still need A or B under not A."
    );
}

#[test]
fn pivot_uses_an_earlier_split_only_when_present() {
    let rows = ["(A() and B()) implies C()", "not (A() and B()) implies C()"];
    let direct = check(&program(&rows, "C()", "C() by lem(A() and B())"));
    let written = check(&program(
        &rows,
        "C()",
        "(A() and B()) or not (A() and B()) by lem(A() and B())\nC() by (A() and B()) or not (A() and B())",
    ));
    assert_eq!(last(&direct)["cited"], json!([]));
    assert_eq!(last(&written)["cited"], json!([2]));
    for doc in [direct, written] {
        assert_eq!(doc["checked"], true, "{doc}");
        assert_eq!(last(&doc)["partners"], json!([[0], [1]]));
    }
    let missing = check(&program(&["A() implies C()"], "C()", "C() by lem(A())"));
    assert!(
        missing["error"]["message"]
            .as_str()
            .unwrap()
            .contains("under not A")
    );
    let idle = check(&program(&["C()"], "C()", "C() by lem(A())"));
    assert_eq!(
        idle["error"]["message"],
        "C is already in scope. A or not A plays no part in reaching it."
    );
}

#[test]
fn refuting_a_case_can_use_disjunction_introduction_in_the_same_scope() {
    let rows = ["A()", "not (A() or B())"];
    for reason in [
        "lnc(A() or B())",
        "lem(A() or B())",
        "(A() or B()) or not (A() or B())",
        "not ((A() or B()) and not (A() or B()))",
    ] {
        let line = format!("false by {reason}");
        let doc = check(&program(&rows, "false", &line));
        assert_eq!(doc["checked"], true, "{doc}");
        assert_eq!(last(&doc)["reading"], "wide");
        assert_eq!(last(&doc)["partners"], json!([[0], [1]]));
        for missing in [&rows[..1], &rows[1..]] {
            assert_eq!(check(&program(missing, "false", &line))["status"], "open");
        }
    }
}

// A heading asks only the rows that it opens, not all that stand above it. So
// the finished branches before it cost the next one little.
#[test]
fn many_branches_side_by_side_are_little_work() {
    let count = 170;
    let each = |write: &dyn Fn(usize) -> String| (0..count).map(write).collect::<String>();
    let any = (0..count).map(|at| format!("A{at}")).collect::<Vec<_>>();
    let any = any.join(" or ");
    let src = format!(
        "predicate G {} spec goal {{ ({any}) implies G }}\nproof goal {{\nassume {any}\n{}G by {any}\ndone\n}}",
        each(&|at| format!(
            "predicate A{at} predicate B{at}
             postulate spec a{at} {{ A{at} implies B{at} }}
             postulate spec b{at} {{ B{at} implies G }}\n"
        )),
        each(&|at| format!("if A{at} {{\nB{at} by a{at}\nG by b{at}\n}}\n")),
    );
    let doc: Value = serde_json::from_str(&check_source(&src, src.len())).unwrap();
    assert_eq!(doc["checked"], true, "{}", doc["error"]);
}
