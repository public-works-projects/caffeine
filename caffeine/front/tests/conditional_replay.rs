//! R-TERM-04 TERM-SPLIT. Replay both guards from a validated common prefix.
#![forbid(unsafe_code)]

use caffeine_front::{parser::parse, service::check_source};
use caffeine_kernel::close_cases;
use serde_json::Value;

fn check(source: &str) -> Value {
    serde_json::from_str(&check_source(source)).unwrap()
}

fn accepted(source: &str) -> Value {
    let reply = check(source);
    assert_eq!(reply["status"], "checked", "{source}\n{reply}");
    reply
}

fn open_arm(source: &str, arm: &str) {
    let reply = check(source);
    assert_eq!(reply["status"], "open", "{source}\n{reply}");
    assert_eq!(reply["error"]["case"], arm, "{source}\n{reply}");
}

const TWO_ARMS: &str = "sort A
predicate P(A)
predicate Q(A)
spec left_fact(a: A) { P(a) implies Q(a) }
postulate left_fact
spec right_fact(a: A) { not (P(a)) implies Q(a) }
postulate right_fact
spec result(a: A) { Q(a) }
proof result {
    if P(a) {
        use left_fact(a)
        close
    } else {
        use right_fact(a)
    }
    close
}";

#[test]
fn local_and_shared_closes_keep_guards_and_dependencies_separate() {
    accepted(TWO_ARMS);
    let document = parse(TWO_ARMS).unwrap();
    let reports = caffeine_kernel::check(&document.decls, None).unwrap();
    assert_eq!(reports[0].axioms, ["left_fact", "right_fact"]);
    let local = TWO_ARMS.replace(
        "use right_fact(a)\n    }\n    close",
        "use right_fact(a)\n        close\n    }",
    );
    accepted(&local);
    open_arm(&TWO_ARMS.replace("        use left_fact(a)\n", ""), "if");
    open_arm(&TWO_ARMS.replace("        use right_fact(a)\n", ""), "else");

    // A proof of Q(a) in one arm would suffice if its use leaked across arms.
    let loses_right = TWO_ARMS
        .replace("P(a) implies Q(a)", "Q(a)")
        .replace("        use right_fact(a)\n", "");
    open_arm(&loses_right, "else");
}

#[test]
fn an_omitted_else_is_a_distinct_negative_arm() {
    let source = "sort A
predicate P(A)
spec result(a: A) {
    h: P(a)
    show P(a)
}
proof result {
    if P(a) { close }
    close
}";
    accepted(source);
    let document = parse(source).unwrap();
    let cases = close_cases(&document.decls, "result").unwrap();
    let names: Vec<_> = cases.iter().map(|case| case.goal.case.as_deref()).collect();
    assert_eq!(names, [Some("if"), Some("else")]);
    open_arm(&source.replace("    h: P(a)\n", ""), "else");
    open_arm(&source.replace("    close\n}", "}"), "else");
}

#[test]
fn proof_guards_can_contain_term_conditionals_but_must_be_boolean() {
    let source = "sort A
predicate P(A)
spec result(a: A, b: A) {
    show (if P(a) then a else b) = (if P(a) then a else b)
}
proof result {
    if (if P(a) then a else b) = a { close } else { close }
}";
    accepted(source);
    let wrong_sort = source.replace("else b) = a {", "else b) {");
    let reply = check(&wrong_sort);
    assert_eq!(reply["status"], "input-error", "{wrong_sort}\n{reply}");
}

#[test]
fn a_guard_can_read_a_prefix_witness_but_not_a_future_witness() {
    let source = "spec choose { exists z: Int. z >= 0 }
postulate choose
spec result { true }
proof result {
    use choose with x
    if x >= 0 {
        close x >= 0
        close
    } else {
        close x >= 0
        close
    }
}";
    accepted(source);
    let late = source
        .replace("    use choose with x\n", "")
        .replace("if x >= 0 {\n", "if x >= 0 {\n        use choose with x\n");
    let reply = check(&late);
    assert_eq!(reply["status"], "input-error", "{late}\n{reply}");
}

#[test]
fn both_arms_inherit_ordinary_arithmetic_labels_and_application_indices() {
    let source = "spec lower(x: Int) { x >= 0 }
postulate lower
spec result(x: Int) { x+x >= 0 }
proof result {
    use lower(x)
    arith base: x >= 0 by lin 1 @1
    if x >= 1 {
        arith first: x+x >= 0 by lin 1 base, 1 @1
        close
    } else {
        arith second: x+x >= 0 by lin 1 base, 1 @1
        close
    }
}";
    accepted(source);
    for (from, to) in [
        (
            "arith second: x+x >= 0 by lin 1 base, 1 @1",
            "arith second: x+x >= 0 by lin 1 base, 1 @2",
        ),
        ("arith base:", "arith renamed:"),
    ] {
        assert!(source.contains(from));
        let changed = source.replace(from, to);
        let reply = check(&changed);
        assert_eq!(reply["status"], "input-error", "{changed}\n{reply}");
    }
}

#[test]
fn each_arm_can_introduce_its_own_witness_and_arithmetic_label() {
    let source = "predicate P(Int)
spec lower { exists n: Int. n >= 0 }
postulate lower
spec upper { exists n: Int. n <= 0 }
postulate upper
spec result(x: Int) { true }
proof result {
    if P(x) {
        use lower with witness
        arith known: witness = witness by norm
        close witness >= 0
        close
    } else {
        use upper with witness
        arith known: witness = witness by norm
        close witness <= 0
        close
    }
}";
    accepted(source);
    let leaked = source
        .replace("use lower with witness", "use lower with sibling")
        .replacen("known: witness = witness", "known: sibling = sibling", 1)
        .replace("close witness >= 0", "close sibling >= 0")
        .replace("close witness <= 0", "close sibling <= 0");
    let reply = check(&leaked);
    assert_eq!(reply["status"], "input-error", "{leaked}\n{reply}");
    assert_eq!(reply["error"]["line"], 16, "{leaked}\n{reply}");
}

#[test]
fn the_guard_supplies_its_exact_fact_without_inferring_integer_bounds() {
    let source = "spec result(x: Int) { true }
proof result {
    if x >= 1 {
        close x >= 1
        close
    } else { close }
}";
    accepted(source);
    open_arm(&source.replace("close x >= 1", "close x >= 0"), "if");
}

#[test]
fn a_failed_prefix_statement_prevents_both_arms_from_replaying() {
    let source = "predicate P(Int)
spec result(x: Int) { true }
proof result {
    close false
    if P(x) { close } else { close }
}";
    let reply = check(source);
    assert_eq!(reply["status"], "open", "{reply}");
    assert_eq!(reply["error"]["line"], 4, "{reply}");
    assert!(reply["error"]["case"].is_null(), "{reply}");
}

#[test]
fn final_goal_arithmetic_is_suspended_during_a_child_statement_check() {
    let source = "predicate P(Int)
spec result(x: Int) {
    h: x >= 1
    show x >= 0
}
proof result {
    arith assumed: x < 0 by lin 1 @goal
    arith contradiction: false by lin 1 h, 1 assumed
    if P(x) { close true } else { close true }
    close
}";
    accepted(source);
    open_arm(
        &source.replace("if P(x) { close true", "if P(x) { close false"),
        "if",
    );
    open_arm(
        &source.replace("else { close true", "else { close false"),
        "else",
    );

    let without_private_proof = source
        .replace("    arith assumed: x < 0 by lin 1 @goal\n", "")
        .replace("    arith contradiction: false by lin 1 h, 1 assumed\n", "");
    open_arm(&without_private_proof, "if");
}
