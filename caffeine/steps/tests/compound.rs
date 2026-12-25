#![forbid(unsafe_code)]
use caffeine_steps::check_source;
use serde_json::{Value, json};

fn run(rows: &[&str], goal: &str, proof: &str) -> Value {
    let mut source = String::from(
        "predicate A() predicate B() predicate C() predicate D() predicate F()
         predicate J() predicate K() predicate R() predicate S()\n",
    );
    let mut body = String::new();
    for (i, row) in rows.iter().enumerate() {
        source += &format!("postulate spec r{i} {{ {row} }}\n");
        body += &format!("{row} by r{i}()\n");
    }
    source += &format!("spec t {{ {goal} }} proof t {{\n{body}{proof}\nclose }}");
    serde_json::from_str(&check_source(&source, source.rfind("close").unwrap())).unwrap()
}

fn last(doc: &Value) -> &Value {
    doc["scope"]["tree"]["facts"]
        .as_array()
        .unwrap()
        .last()
        .unwrap()
}

const AB: &str = "A() or B()";
const CD: &str = "C() or D()";
const USE: &str = "F() by A() or B()";
const RULE: &str = "(A() or B()) implies ((C() or D()) implies F())";

#[test]
fn curried_and_one_sided_rules_share_the_whole_written_condition() {
    for rules in [
        vec![RULE],
        vec!["((A() or B()) and (C() or D())) implies F()"],
        vec!["(D() or C()) implies ((B() or A()) implies F())"],
        vec![
            "(A() and (C() or D())) implies F()",
            "(B() and (C() or D())) implies F()",
        ],
    ] {
        let mut rows = vec![AB, CD];
        rows.extend(rules);
        let doc = run(&rows, "F()", USE);
        assert_eq!(doc["checked"], true, "{doc}");
        assert_eq!(last(&doc)["cited"], json!([0]));
        let partners: Vec<_> = (1..rows.len()).map(|i| vec![i]).collect();
        assert_eq!(last(&doc)["partners"], json!(partners));
        for i in 0..rows.len() {
            let mut missing = rows.clone();
            missing.remove(i);
            assert_eq!(run(&missing, "F()", USE)["status"], "open");
        }
    }
}

#[test]
fn signed_equivalences_can_share_atoms_without_dropping_a_condition() {
    let rule = "(A() or B()) implies ((A() iff B()) implies F())";
    for premise in ["A() iff B()", "B() iff A()", "not A() iff not B()"] {
        let doc = run(&[AB, premise, rule], "F()", USE);
        assert_eq!(doc["checked"], true, "{doc}");
        assert_eq!(last(&doc)["cited"], json!([0]));
    }
    for other in ["not (A() iff B())", "A() iff not B()", "A() iff C()"] {
        assert_eq!(run(&[AB, other, rule], "F()", USE)["status"], "open");
    }
    let nested = "C() implies ((A() iff (B() iff D())) implies F())";
    let rows = ["C()", "A() iff (B() iff D())", nested];
    let doc = run(&rows, "F()", "F() by C()");
    assert_eq!(doc["checked"], true, "{doc}");
    assert_eq!(last(&doc)["partners"], json!([[1], [4]]));
}

#[test]
fn only_written_links_may_give_credit_to_a_detour() {
    let cases: &[(&[&str], &str, &str)] = &[
        (&["B()"], "not B() or B()", "B()"),
        (&["D()"], "D() or (B() implies B())", "D()"),
        (
            &["A()", "D()", "A() implies (D() implies D())"],
            "D()",
            "A()",
        ),
        (
            &["A() iff A()", "(A() iff A()) implies B()"],
            "B()",
            "A() iff A()",
        ),
        (
            &["D()", "not B()", "B() iff (B() and D())"],
            "not B()",
            "D()",
        ),
        (
            &["A()", "A() implies (A() or B())"],
            AB,
            "A() implies (A() or B())",
        ),
    ];
    for (rows, goal, reason) in cases {
        let line = format!("{goal} by {reason}");
        let doc = run(rows, goal, &line);
        assert_eq!(doc["checked"], true, "{doc}");
        assert!(!last(&doc)["cited"].as_array().unwrap().is_empty());
        let less = &rows[..rows.len() - 1];
        if *reason == "A() implies (A() or B())" {
            // The rule itself is true by form, but it needs A to give the result.
            assert_eq!(run(&rows[1..], goal, &line)["status"], "open");
        } else {
            assert_eq!(run(less, goal, &line)["status"], "open");
        }
    }
}

#[test]
fn private_definitions_cannot_join_siblings_or_activate_an_unused_rule() {
    for rows in [
        vec!["A() and B()"],
        vec!["A()", "B()", "(A() and B()) implies J()"],
        vec!["A()", "B()", "J() implies (A() and B())"],
        vec!["A()", "S()", "S() implies (A() and B())"],
        vec!["A()", "B()", "J() implies ((A() and B()) implies B())"],
    ] {
        let doc = run(&rows, "B()", "B() by A()");
        assert_eq!(doc["status"], "open", "{doc}");
        assert!(
            doc["error"]["message"]
                .as_str()
                .unwrap()
                .contains("plays no part")
        );
    }
    let joined = ["B() and (B() or C())", "C()"];
    assert_eq!(run(&joined, AB, "A() or B() by C()")["status"], "open");
    let unrelated = run(&["D()"], "A() or not A()", "A() or not A() by D()");
    assert_eq!(unrelated["status"], "open");
    let linked = ["A()", "B()", "(A() and B()) implies J()", "J() implies B()"];
    assert_eq!(run(&linked, "B()", "B() by A()")["checked"], true);
}

#[test]
fn a_local_compound_keeps_its_actual_support() {
    let rows = [AB, "K() implies (C() or D())", RULE];
    for goal in ["K() implies F()", "F()"] {
        let doc = run(&rows, goal, &format!("assume K()\n{USE}"));
        assert_eq!(doc["checked"], goal != "F()", "{doc}");
        assert_eq!(last(&doc)["support"], json!([3]));
        assert_eq!(last(&doc)["scope"], 1);
    }
}

fn bulk(n: usize, pair: bool, split: bool) -> Value {
    let mut source = String::from("predicate P() predicate Q() predicate R()\n");
    let mut parts = vec![];
    for i in 0..n {
        source += &format!("predicate X{i}() predicate Y{i}()\n");
        parts.push(if pair {
            format!("(X{i}() and Y{i}())")
        } else {
            format!("X{i}()")
        });
    }
    let row = parts.join(if pair { " or " } else { " and " });
    let (a, b, step) = if split {
        (
            "P() and Q() implies R()",
            "not (P() and Q()) implies R()",
            "lem(P() and Q())",
        )
    } else {
        ("P()", "P() implies R()", "b()")
    };
    source += &format!(
        "postulate spec bulk {{ {row} }} postulate spec a {{ {a} }}
        postulate spec b {{ {b} }} spec t {{ R() }} proof t {{
        {row} by bulk()
        {a} by a()
        {}R() by {step}
        close }}",
        if split {
            format!("{b} by b()\n")
        } else {
            String::new()
        }
    );
    serde_json::from_str(&check_source(&source, source.rfind("close").unwrap())).unwrap()
}

#[test]
fn optional_arm_display_cannot_veto_a_proof_after_omitting_an_oversize_product() {
    let doc = bulk(13, true, true);
    assert_eq!(doc["checked"], true, "{doc}");
    assert_eq!(last(&doc)["reading"], "wide");
}

#[test]
fn direct_marked_closure_needs_no_labels_for_a_large_unrelated_row() {
    let doc = bulk(285, false, false);
    assert_eq!(doc["checked"], true, "{}", doc["error"]);
}

#[test]
fn a_complete_prefix_near_the_work_limit_does_not_need_a_second_proof() {
    let doc = bulk(273, false, true);
    assert_eq!(doc["checked"], true, "{}", doc["error"]);
    assert_eq!(last(&doc)["reading"], "wide");
}
