#![forbid(unsafe_code)]

use caffeine_front::{
    parser::parse,
    service::{check_source, scope_source},
};
use caffeine_kernel::close_cases;
use serde_json::Value;

fn check(source: &str) -> Value {
    serde_json::from_str(&check_source(source)).unwrap()
}

fn scope(source: &str, at: &str) -> Value {
    let reply: Value =
        serde_json::from_str(&scope_source(source, source.find(at).unwrap())).unwrap();
    assert_eq!(reply["status"], "scope", "{reply}");
    reply
}

const PRIVATE: &str = "spec proofOfBound(x: Int) {
    h: x >= 0
    show true
}
proof proofOfBound {
    arith prior: x >= 0 by lin 1 h
    arith assumed: x < 0 by lin 1 @goal
    arith copy: x < 0 by lin 1 assumed
    .
    arith contradiction: false by lin 1 prior, 1 copy
    close x >= 0
    arith still: x >= 0 by lin 1 prior
    close
}";

#[test]
fn a_private_contradiction_can_close_just_its_own_target() {
    let reply = check(PRIVATE);
    assert_eq!(reply["checked"], true, "{reply}");
    let false_goal = check(&PRIVATE.replace("show true", "show false"));
    assert_eq!(false_goal["status"], "open", "{false_goal}");
    for invalid in [
        PRIVATE.replace(
            "arith still: x >= 0 by lin 1 prior",
            "arith still: x < 0 by lin 1 copy",
        ),
        PRIVATE.replace("arith still: x >= 0 by lin 1 prior", "use assumed"),
        PRIVATE.replace("arith still:", "arith assumed:"),
        PRIVATE.replace("close x >= 0", "close x > 0"),
    ] {
        let reply = check(&invalid);
        assert!(!reply["checked"].as_bool().unwrap(), "{reply}");
    }
}

#[test]
fn the_cursor_shows_the_statement_and_erases_only_private_working() {
    let before = scope(PRIVATE, "close x");
    assert_eq!(before["goals"][0]["kind"], "statement");
    assert_eq!(before["goals"][0]["check_index"], 0);
    let rows = before["facts"].as_array().unwrap();
    assert_eq!(
        rows.iter().filter(|r| r["local_to_goal"] == true).count(),
        3
    );
    assert_eq!(before["goals"].as_array().unwrap().len(), 2);
    let after = scope(PRIVATE, "arith still");
    let rows = after["facts"].as_array().unwrap();
    assert_eq!(rows.len(), 3, "{after}");
    assert_eq!(rows[1]["label"], "prior");
    assert_eq!(rows[2]["kind"], "statement");
    assert_eq!(rows[2]["span"]["start"], PRIVATE.find("close x").unwrap());
    assert_eq!(after["goals"].as_array().unwrap().len(), 1);
    let changed = PRIVATE.replace("close x >= 0", "close x > 0");
    assert!(scope(&changed, "arith copy")["error"].is_string());
}

const EARLY: &str = "predicate P(Int)
spec supply(x: Int) { P(x) }
postulate supply
spec t(x: Int) { true }
proof t {
    close P(x)
    use supply(x)
    close
}";

#[test]
fn failed_intermediate_stops_at_its_own_target_and_cannot_see_a_later_use() {
    let reply = check(EARLY);
    assert_eq!(reply["status"], "open", "{reply}");
    assert_eq!(reply["error"]["line"], 6);
    let doc = parse(EARLY).unwrap();
    let cases = close_cases(&doc.decls, "t").unwrap();
    assert_eq!(cases[0].goal.check, Some(0));
    assert!(cases[0].goal.instances.is_empty());
    assert!(cases[0].goal.original.contains("P(x)"));
    let after = scope(EARLY, "    close\n}");
    assert!(after["facts"].as_array().unwrap().is_empty());
    let valid = EARLY.replace(
        "close P(x)\n    use supply(x)",
        "use supply(x)\n    close P(x)",
    );
    let checked = check(&valid);
    assert_eq!(checked["checked"], true, "{checked}");
    assert_eq!(checked["postulates"][0], "supply");
    assert_eq!(check(&valid.replace("    close\n}", "}"))["status"], "open");
}

#[test]
fn a_later_witness_cannot_supply_an_earlier_goal_reference() {
    let src = "spec choose { exists z: Int. z >= 0 }
postulate choose
spec result { true }
proof result {
    use choose with x
    arith local: x < 0 by lin 1 @goal
    close x >= 0
    close
}";
    let reply = check(src);
    assert_eq!(reply["checked"], true, "{reply}");
    let bad = src
        .replace("    use choose with x\n", "")
        .replace("    close x", "    use choose with x\n    close x")
        .replace("local: x < 0", "local: 0 = 0")
        .replace("1 @goal", "0 @goal");
    let rejected = check(&bad);
    assert_eq!(rejected["status"], "input-error", "{rejected}");
}

#[test]
fn dot_preserves_instances_and_clears_only_search_permissions() {
    let src = EARLY.replace(
        "close P(x)\n    use supply(x)",
        "allow supply\n    use supply(x)\n    .\n    .\n    close P(x)",
    );
    let reply = check(&src);
    assert_eq!(reply["checked"], true, "{reply}");
    let view = scope(&src, "close P");
    assert_eq!(view["allows"].as_array().unwrap().len(), 0);
    assert_eq!(view["facts"][0]["kind"], "use");
    assert!(!reply["warnings"].to_string().contains("allow supply"));
    let late = check(&src.replace(
        "allow supply\n    use supply(x)\n    .",
        "allow supply\n    .\n    use supply(x)",
    ));
    assert!(
        late["warnings"].to_string().contains("allow supply"),
        "{late}"
    );
}

#[test]
fn the_negation_of_a_conjunction_does_not_supply_either_negated_conjunct() {
    let source = "spec pair(x: Int) {
    h: x >= 0
    show true
}
proof pair {
    arith assumed: x < 0 by lin 1 @goal
    close x >= 0 and x > 0
    close
}";
    let reply = check(source);
    assert_eq!(reply["status"], "input-error", "{reply}");
    assert_eq!(reply["error"]["line"], 6, "{reply}");
    let valid = source.replace(" and x > 0", "");
    assert_eq!(check(&valid)["checked"], true);
}

#[test]
fn shared_close_cannot_rescue_a_failed_statement_or_skip_a_sibling() {
    let src = "data Side = Left | Right
predicate P(Side)
spec demo(s: Side) { P(s) }
proof demo {
    match s {
        Left { close false }
        Right { }
    }
    close
}";
    let reply = check(src);
    assert_eq!(reply["status"], "open", "{reply}");
    assert_eq!(reply["error"]["case"], "Left");
    assert_eq!(reply["error"]["line"], 6);
    let other = &reply["error"]["other_arms"][0];
    assert_eq!(other["case"], "Right");
    assert_eq!(other["line"], 7);
    let view = scope(src, "    close\n}");
    let goals = view["goals"].as_array().unwrap();
    assert_eq!(goals.len(), 3, "{view}");
    assert_eq!(goals[0]["text"], "Left: close false");
    assert_eq!(goals[2]["text"], "Right: P(Right)");
    assert!(
        !check(&src.replace("P(s)", "true"))["checked"]
            .as_bool()
            .unwrap()
    );
}
