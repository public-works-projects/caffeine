#![forbid(unsafe_code)]

use caffeine_steps::check_source;
use serde_json::Value;

const INDEPENDENT: &str = r#"predicate A
predicate P
postulate spec seed { P }
spec trial { P }
proof trial {
    if A {
        P by seed
    }
    close
}
"#;

fn at(source: &str, offset: usize) -> Value {
    serde_json::from_str(&check_source(source, offset)).unwrap()
}

fn finish(source: &str) -> Value {
    at(source, source.rfind("close").unwrap())
}

fn expect(source: &str, status: &str) -> Value {
    let reply = finish(source);
    assert_eq!(reply["status"], status, "{source}\n{reply}");
    reply
}

fn add_after(source: &str, before: &str, line: &str) -> String {
    assert!(source.contains(before));
    source.replacen(before, &format!("{before}\n{line}"), 1)
}

fn placements_of(reply: &Value, formula: &str) -> Vec<Value> {
    reply["scope"]["tree"]["facts"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["formula"] == formula)
        .map(|f| f["scope"].clone())
        .collect()
}

#[test]
fn an_independent_result_still_needs_an_explicit_exit() {
    let blocked = expect(INDEPENDENT, "open");
    let placements = placements_of(&blocked, "P");
    assert_eq!(placements.len(), 1);
    assert_ne!(placements[0], blocked["scope"]["tree"]["root"]);

    let exported = add_after(INDEPENDENT, "        P by seed", "        unrestrict P");
    let reply = expect(&exported, "checked");
    let at_lift = exported.find("unrestrict P").unwrap();
    let incoming = at(&exported, at_lift);
    let held = incoming["scope"]["tree"]["facts"]
        .as_array()
        .unwrap()
        .iter()
        .find(|r| r["formula"] == "P")
        .unwrap();
    assert_eq!(held["can_unrestrict"], true, "{held}");
    let placements = placements_of(&reply, "P");
    assert_eq!(placements.len(), 2);
    assert_ne!(placements[0], placements[1]);
    assert_eq!(placements[1], reply["scope"]["tree"]["root"]);
}

#[test]
fn close_uses_the_implicit_conditional_without_writing_it() {
    let src = INDEPENDENT.replace("spec trial { P }", "spec trial { A implies P }");
    let r = expect(&src, "checked");
    assert!(placements_of(&r, "A implies P").is_empty());
    let explicit = src.replace("    close", "    A implies P by A implies P\n    close");
    expect(&explicit, "checked");
    let lost = explicit.replace("        P by seed\n", "");
    expect(&lost, "open");
}

#[test]
fn explicit_lifting_is_visible_to_later_siblings_only() {
    let src = r#"predicate A
predicate P
predicate Q
postulate spec seed { P }
postulate spec finish { P implies Q }
spec trial { Q }
proof trial {
    if A {
        P by seed
        unrestrict P
    } else {
        Q by finish
    }
    Q by finish
    close
}
"#;
    expect(src, "checked");
    let no_lift = src.replace("        unrestrict P\n", "");
    let failed = expect(&no_lift, "open");
    let start = failed["error"]["span"]["start"].as_u64().unwrap() as usize;
    assert_eq!(start, no_lift.find("Q by finish").unwrap(), "{failed}");

    let later_lift = src.replace(
        "        P by seed\n        unrestrict P\n    } else {\n        Q by finish",
        "        Q by finish\n    } else {\n        P by seed\n        unrestrict P",
    );
    assert_ne!(later_lift, src);
    let failed = expect(&later_lift, "open");
    let start = failed["error"]["span"]["start"].as_u64().unwrap() as usize;
    assert_eq!(start, later_lift.find("Q by finish").unwrap(), "{failed}");
}

#[test]
fn a_single_export_can_cross_every_independent_wall() {
    let src = INDEPENDENT
        .replace("predicate A", "predicate A\npredicate B")
        .replace(
            "        P by seed",
            "        if B {\n            P by seed\n            unrestrict P\n        }",
        );
    let reply = expect(&src, "checked");
    let placements = placements_of(&reply, "P");
    assert!(placements.contains(&reply["scope"]["tree"]["root"]));
    assert_eq!(
        placements
            .iter()
            .filter(|scope| **scope == reply["scope"]["tree"]["root"])
            .count(),
        1
    );
}

#[test]
fn export_can_reach_the_outer_arm_but_stops_at_its_guard() {
    let src = r#"predicate A
predicate B
predicate P
predicate Q
postulate spec seed { A implies P }
postulate spec finish { P implies Q }
spec trial { A implies Q }
proof trial {
    if A {
        if B {
            P by seed
            unrestrict P
        }
        Q by finish
    }
    A implies Q by A implies Q
    close
}
"#;
    let reply = expect(src, "checked");
    let placements = placements_of(&reply, "P");
    assert!(placements.len() >= 2, "{reply}");
    assert!(!placements.contains(&reply["scope"]["tree"]["root"]));
    let exterior = src.replace(
        "        Q by finish\n    }\n    A implies Q by A implies Q",
        "    }\n    Q by finish",
    );
    expect(&exterior, "open");
}

#[test]
fn direct_and_transitive_dependencies_on_branch_assumptions_cannot_be_exported() {
    let src = r#"predicate A
predicate P
predicate Q
postulate spec seed { A implies P }
postulate spec finish { P implies Q }
spec trial { Q }
proof trial {
    if A {
        P by seed
        Q by finish
        unrestrict Q
    }
    close
}
"#;
    let reply = finish(src);
    assert_eq!(reply["checked"], false, "{reply}");
    let diagnostic = &reply["error"]["span"];
    let at_lift = src.find("unrestrict Q").unwrap();
    let pos = diagnostic["start"].as_u64().unwrap() as usize;
    assert!(
        (at_lift..at_lift + "unrestrict Q".len()).contains(&pos),
        "{reply}"
    );
    let scope = at(src, at_lift);
    let held = scope["scope"]["tree"]["facts"]
        .as_array()
        .unwrap()
        .iter()
        .find(|r| r["formula"] == "Q")
        .unwrap();
    assert_eq!(held["can_unrestrict"], false, "{held}");

    let prior_failed_test = r#"predicate A
predicate B
predicate F
postulate spec noA { not A implies F }
spec trial { F }
proof trial {
    cases {
        A {}
        B {
            F by noA
            unrestrict F
        }
        else {}
    }
    close
}
"#;
    let reply = finish(prior_failed_test);
    assert_eq!(reply["checked"], false, "{reply}");
    assert!(!placements_of(&reply, "F").contains(&reply["scope"]["tree"]["root"]));
}

#[test]
fn unrestrict_needs_a_prior_fact_and_a_wall() {
    let missing = INDEPENDENT.replace("P by seed", "unrestrict P\n        P by seed");
    assert_eq!(finish(&missing)["checked"], false);
    let top = INDEPENDENT.replace(
        "    if A {\n        P by seed\n    }",
        "    P by seed\n    unrestrict P",
    );
    assert_eq!(finish(&top)["checked"], false);
}

#[test]
fn a_local_input_requires_its_own_export_before_the_dependent_row() {
    let src = r#"predicate A
predicate P
predicate Q
postulate spec seed { P }
postulate spec next { P implies Q }
spec t { Q }
proof t {
    if A {
        P by seed
        Q by next
        unrestrict P
        unrestrict Q
    }
    close
}
"#;
    let reply = expect(src, "checked");
    let earlier = at(src, src.find("unrestrict P").unwrap());
    let later = at(src, src.find("unrestrict Q").unwrap());
    let can = |r: &Value| {
        r["scope"]["tree"]["facts"][2]["can_unrestrict"]
            .as_bool()
            .unwrap()
    };
    assert!(!can(&earlier));
    assert!(can(&later));
    assert!(!can(&reply));
    expect(&src.replace("        unrestrict P\n", ""), "open");
}

#[test]
fn ordered_discharge_restores_every_failed_test_and_a_body_citation_works() {
    let src = r#"predicate A
predicate B
predicate F
postulate spec step { not A implies F }
spec t { (not A and B) implies F }
proof t {
    cases { A {} else B { F by step } }
    (not A and B) implies F by F
    close
}
"#;
    let reply = expect(src, "checked");
    let rows = reply["scope"]["tree"]["facts"].as_array().unwrap();
    let result = rows.last().unwrap();
    assert_eq!(
        result["discharged"],
        reply["scope"]["tree"]["scopes"][2]["assumptions"]
    );
    assert_eq!(result["support"].as_array().unwrap().len(), 0);
    expect(
        &src.replace("(not A and B) implies F", "B implies F"),
        "open",
    );
}

#[test]
fn closing_a_block_cannot_be_repaired_by_late_evidence() {
    let source = r#"predicate P
predicate Q
postulate spec law { P iff Q }
spec t { Q }
proof t {
    if P {} else {}
    P iff Q by law
    Q by lem(P)
    close
}
"#;
    let reply = expect(source, "open");
    assert!(placements_of(&reply, "Q").is_empty());
    assert!(placements_of(&reply, "not Q").is_empty());
    assert_eq!(reply["can_suggest"], false);
}

#[test]
fn nested_equivalence_waits_for_another_edge_and_plain_arrows_stay_positive() {
    let source = r#"predicate P
predicate Q
predicate R
postulate spec law { P iff (P iff Q) }
postulate spec arrow { R implies P }
spec t { P or not P }
proof t {
    P iff (P iff Q) by law
    R implies P by arrow
    if P { if P {} } else {}
    P or not P by lem(P)
    close
}
"#;
    let reply = expect(source, "checked");
    // The inner `if P` covers everything under P, so it lifts Q.
    assert_eq!(placements_of(&reply, "Q"), [2, 1]);
    assert!(placements_of(&reply, "not R").is_empty());
    assert_eq!(placements_of(&reply, "not (P iff Q)"), [3]);
}

#[test]
fn single_opening_under_flat_assume_uses_the_existing_goal_path() {
    let src = r#"predicate A
predicate B
predicate F
postulate spec step { A implies F }
spec t { A implies F }
proof t {
    assume A
    if B { F by step } else { F by step }
    F by lem(B)
    close
}
"#;
    let reply = expect(src, "checked");
    // The block lifts F to its own place, and the line says it again.
    assert_eq!(placements_of(&reply, "F"), [2, 3, 1, 1]);
    let unwritten = expect(&src.replace("    F by lem(B)\n", ""), "checked");
    assert_eq!(placements_of(&unwritten, "F"), [2, 3, 1]);
}

#[test]
fn contextual_names_and_nesting_bound() {
    let src = r#"sort A
predicate cases
postulate spec seed { cases }
spec t(unrestrict: A) { unrestrict = unrestrict }
proof t {
    cases by seed
    unrestrict = unrestrict by refl
    close
}
"#;
    expect(src, "checked");
    let nested = |n| {
        INDEPENDENT.replace(
            "    if A {\n        P by seed\n    }",
            &format!("{}{}\n    P by seed", "if A { ".repeat(n), "}".repeat(n)),
        )
    };
    expect(&nested(32), "checked");
    expect(&nested(33), "unsupported");
}
