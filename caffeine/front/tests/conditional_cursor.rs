#![forbid(unsafe_code)]

use caffeine_front::service::scope_source;
use serde_json::{Value, json};

fn before(source: &str, marker: &str) -> Value {
    let offset = source.find(marker).unwrap();
    let reply: Value = serde_json::from_str(&scope_source(source, offset)).unwrap();
    assert_eq!(reply["status"], "scope", "{reply}");
    reply
}

fn text<'a>(source: &'a str, row: &Value) -> &'a str {
    let offset = |key: &str| row["span"][key].as_u64().unwrap() as usize;
    &source[offset("start")..offset("end")]
}

const SOURCE: &str = "predicate P(Int)
spec positive(x: Int) { x >= 1 }
postulate positive
spec demo(x: Int) { x >= 0 }
proof demo {
    allow positive
    use positive(x)
    arith ordinary: x >= 1 by lin 1 @1
    arith private: x < 0 by lin 1 @goal
    if P(x) {
        .
        close x >= 1
        arith clash: false by lin 1 ordinary, 1 private
    } else {
        arith other: false by lin 1 ordinary, 1 private
    }
    close
}";

#[test]
fn prefix_guard_and_child_facts_keep_their_own_ranges() {
    let inside = before(SOURCE, "close x >= 1");
    assert_eq!(inside["path"], json!(["if"]));
    assert_eq!(inside["allows"], json!([]));
    let facts = inside["facts"].as_array().unwrap();
    assert_eq!(facts.len(), 3, "{inside}");
    assert_eq!(text(SOURCE, &facts[0]), "use positive(x)");
    assert_eq!(
        text(SOURCE, &facts[1]),
        "arith ordinary: x >= 1 by lin 1 @1"
    );
    assert_eq!(facts[2]["kind"], "guard");
    assert_eq!(text(SOURCE, &facts[2]), "P(x)");
    assert_eq!(inside["goals"][0]["check_index"], 0);
    let restored = before(SOURCE, "arith clash");
    assert_eq!(restored["facts"][2]["label"], "private");
    assert_eq!(restored["facts"][2]["local_to_goal"], true);
    assert_eq!(text(SOURCE, &restored["facts"][4]), "close x >= 1");
    let other = before(SOURCE, "arith other");
    assert_eq!(other["path"], json!(["else"]));
    assert_eq!(other["allows"][0]["name"], "positive");
    assert_eq!(other["facts"].as_array().unwrap().len(), 4);
    assert_eq!(other["facts"][3]["text"], "(P(x) implies false)");
    assert_eq!(text(SOURCE, &other["facts"][3]), "P(x)");
}

#[test]
fn the_parent_cursor_respects_the_shared_close_and_missing_coverage() {
    let pending = before(SOURCE, "    close\n}");
    assert_eq!(pending["goals"].as_array().unwrap().len(), 2, "{pending}");
    assert!(pending["error"].is_null());
    let closed: Value = serde_json::from_str(&scope_source(SOURCE, SOURCE.len() - 1)).unwrap();
    let missing = SOURCE.replace("    close\n}", "}");
    let unclosed: Value = serde_json::from_str(&scope_source(&missing, missing.len() - 1)).unwrap();
    assert_eq!(unclosed["goals"].as_array().unwrap().len(), 2);
    assert!(
        unclosed["error"]
            .as_str()
            .unwrap()
            .contains("missing close")
    );
    assert_eq!(closed["goals"], json!([]));
}

#[test]
fn a_failed_prefix_supplies_neither_branch_with_an_assumption() {
    let bad = SOURCE.replace("    if P(x)", "    close false\n    if P(x)");
    let point = before(&bad, "arith other");
    assert!(point["error"].is_string());
    assert_eq!(point["path"], json!(["else"]));
    assert_eq!(point["scope_span"]["start"], bad.find("else").unwrap());
    assert!(
        point["facts"]
            .as_array()
            .unwrap()
            .iter()
            .all(|f| f["kind"] != "guard")
    );
    assert_eq!(text(&bad, &point["facts"][0]), "use positive(x)");
}

#[test]
fn a_forged_one_sided_split_cannot_turn_its_guard_into_a_theorem() {
    use caffeine_kernel::{
        check, close_cases,
        syntax::{DeclKind, ProofKind},
    };
    let mut doc = caffeine_front::parser::parse(
        "predicate P(Int)\nspec demo(x: Int) { P(x) }\nproof demo { if P(x) { close } }",
    )
    .unwrap();
    let decl = doc.decls.last_mut().unwrap();
    let DeclKind::Theorem { proof, .. } = &mut decl.kind else {
        unreachable!()
    };
    let ProofKind::Guarded { arms, .. } = &mut proof.kind else {
        unreachable!()
    };
    arms.truncate(1);
    assert!(check(&doc.decls, None).is_err());
    assert!(close_cases(&doc.decls, "demo").is_err());
}
