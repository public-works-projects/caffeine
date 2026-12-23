#![forbid(unsafe_code)]

use caffeine_discovery::Observation;
use caffeine_front::{
    parser::parse,
    service::{check_source, suggest_source},
};
use caffeine_kernel::check;
use serde_json::Value;

const EXAMPLES: &str = include_str!("../../examples/arithmetic.caf");
const WEIGHTED: &str = include_str!("../../examples/arithmetic.open.caf");

fn status(source: &str) -> Value {
    serde_json::from_str(&check_source(source)).unwrap()
}

fn observed(source: &str) -> Value {
    let reply = suggest_source(source, |_| {
        Ok(Observation {
        output:"unsat\n".into(),
        assertions:vec!["[]".into();3],
        events:vec![r#"arithmetic {"kind":"linear_conflict","terms":[],"rows":[{"atom":99,"negated":false,"coefficient":"1"}]}"#.into()],
        ..Observation::default()
    })
    });
    serde_json::from_str(&reply).unwrap()
}

#[test]
fn examples_replay_with_no_worker_and_keep_definition_dependencies() {
    let document = parse(EXAMPLES).unwrap();
    let reports = check(&document.decls, None).unwrap();
    assert_eq!(reports.len(), 6);
    assert!(reports.iter().all(|report| report.axioms.is_empty()));
    assert_eq!(reports.last().unwrap().direct, ["double_eq"]);
    for changed in [
        EXAMPLES.replace("1 hx, 2 hy", "1 hx, 1 hy"),
        EXAMPLES.replace("1 hx, 2 hy", "-1 hx, 2 hy"),
        EXAMPLES.replace("round odd 2", "round odd 0"),
        EXAMPLES.replace("by product hx hy", "by product hx hx"),
        EXAMPLES.replace("use double(x)", ""),
        EXAMPLES.replace("1 @1", "1 @2"),
        EXAMPLES.replace("arith area:", "arith hx:"),
        EXAMPLES.replace("arith area:", "arith total:"),
    ] {
        parse(&changed).expect("control reaches kernel");
        assert_eq!(status(&changed)["status"], "input-error", "{changed}");
    }
}

fn proof(context: &str, goal: &str, steps: &str) -> String {
    format!(
        "spec test(x: Int, y: Int) {{\n{context}\nshow {goal}\n}}\nproof test {{\n{steps}\nclose\n}}"
    )
}

#[test]
fn exact_signed_arithmetic_and_bidirectional_equality() {
    let big = "-999999999999999999999999999999999999999999999999999999999";
    let identity = format!("({big}-x)*(x+1) = {big}*x+{big}-x*x-x");
    for (premises, goal, steps) in [
        (
            "",
            identity.as_str(),
            format!("arith a: {identity} by norm"),
        ),
        ("", "x*x >= 0", "arith a: x*x >= 0 by square x".into()),
        (
            "h: x = y",
            "x*x = y*x",
            "arith a: x*x = y*x by scale h x".into(),
        ),
        (
            "h: x = y",
            "y - x = 0",
            "arith a: y - x = 0 by lin -1 h".into(),
        ),
        (
            "a: x <= y\nb: y <= x",
            "x = y",
            "arith c: x = y by antisymm a b".into(),
        ),
        (
            "a: 2*x >= -3",
            "x >= -1",
            "arith b: x >= -1 by round a 2".into(),
        ),
        (
            "a: x >= y",
            "not (x < y)",
            "arith b: false by lin 1 a, 1 @goal".into(),
        ),
    ] {
        let result = status(&proof(premises, goal, &steps));
        assert_eq!(result["checked"], true, "{steps} {result}");
    }
}

#[test]
fn rejected_rows_cannot_be_rescued_by_a_trivial_goal() {
    for (premises, steps) in [
        ("a: 2*x >= -2", "arith b: x >= 0 by round a 2"),
        ("a: x = y", "arith b: x*y >= 0 by product a a"),
        ("a: x >= y", "arith b: x*x >= y*x by scale a x"),
        ("a: x >= y", "arith b: x = y by antisymm a a"),
        (
            "a: x >= y",
            "arith b: x >= y by lin 1 c\narith c: x >= y by lin 1 a",
        ),
        ("", "arith b: x = y by norm"),
        ("", "arith b: x*x >= 0 by square (x = x)"),
    ] {
        let src = proof(premises, "x = x", steps);
        parse(&src).expect("control reaches kernel");
        let result = status(&src);
        assert_eq!(result["status"], "input-error", "{steps} {result}");
    }
}

#[test]
fn no_implicit_integer_search_or_export_of_local_assumptions() {
    for source in [
        proof("", "2 * 3 = 6", ""),
        proof("", "x >= 0", "arith local: x < 0 by lin 1 @goal"),
        proof("", "x >= 0", "arith a: x*x >= 0 by square x"),
        EXAMPLES.replace("    close", ""),
    ] {
        let reply = status(&source);
        assert_eq!(reply["status"], "open", "{reply}");
    }
    let huge = "1".repeat(1300);
    let reply = status(&proof(
        "h: x >= 0",
        "x >= 0",
        &format!("arith b: x >= 0 by lin {huge} h"),
    ));
    assert_eq!(reply["status"], "open", "{reply}");
    assert!(reply["summary"].as_str().unwrap().contains("budget"));
}

#[test]
fn invalid_observations_cannot_authorize_or_claim_a_proof() {
    let false_claim = WEIGHTED.replace("+ 6\n", "+ 7\n");
    let reply = observed(&false_claim);
    assert_eq!(reply["cases"][0]["solver_result"]["answer"], "unsat");
    assert_eq!(reply["checked"], false);
    assert!(reply["proposal"].is_null());
    assert!(reply["cases"][0]["arithmetic_origin"].is_null());
    let reply = observed(WEIGHTED);
    let case = &reply["cases"][0];
    assert_eq!(case["arithmetic_origin"]["kind"], "source");
    assert_eq!(case["untranslatable_events"][0]["index"], 0);
    assert_eq!(case["checked"], false);
    let edited = reply["proposal"].as_str().unwrap();
    assert_eq!(status(edited)["checked"], true);
}

#[test]
fn integer_goals_do_not_offer_boolean_counterexamples() {
    for source in [WEIGHTED.to_owned(), WEIGHTED.replace("+ 6\n", "+ 7\n")] {
        let check = status(&source);
        let reply = observed(&source);
        assert_eq!(check["status"], "open");
        assert_eq!(check["error"], reply["diagnostic"]);
        assert_eq!(check["error"]["assignment"], Value::Null);
        let message = check["error"]["message"].as_str().unwrap();
        assert!(message.contains("`close` does not infer integer bounds"));
        assert!(message.contains("`arith`"));
        assert!(!message.contains("is false"));
    }
}

#[test]
fn both_editor_services_point_to_the_rejected_step_and_explain_it() {
    for (step, why) in [
        (
            "false by lin 1 @goal, 1 hx, 1 hy",
            "still contains variable terms",
        ),
        (
            "false by lin 1 @goal, -1 hx, 2 hy",
            "weight on input 2 is negative",
        ),
        (
            "false by lin 1 @goal, 1 hx, 2 other",
            "'other' does not name",
        ),
        ("x >= 6*z + 7 by lin 1 hx, 2 hy", "does not establish"),
        ("x >= 0 by round hx 0", "divisor must be positive"),
    ] {
        let source = WEIGHTED.replace("    close", &format!("    arith bad: {step}\n    close"));
        let check = status(&source);
        let reply = observed(&source);
        assert_eq!(check["status"], "input-error", "{check}");
        assert_eq!(check["error"], reply["diagnostic"]);
        assert_eq!(reply["status"], "input-error");
        let err = &reply["diagnostic"];
        assert_eq!(err["line"], 7);
        assert_eq!(err["column"], 5);
        let message = err["message"].as_str().unwrap();
        assert!(
            message.contains("arith bad:") && message.contains(why),
            "{message}"
        );
        assert!(reply["proposal"].is_null());
    }
}

#[test]
fn a_valid_but_insufficient_line_is_distinct_from_an_error() {
    let source = WEIGHTED.replace(
        "    close",
        "    arith first: x >= 2*y + 2 by lin 1 hx\n    close",
    );
    let check = status(&source);
    let reply = observed(&source);
    assert_eq!(check["status"], "open");
    assert_eq!(check["error"], reply["diagnostic"]);
    assert!(
        check["summary"]
            .as_str()
            .unwrap()
            .contains("`arith first` checked")
    );
    assert_eq!(reply["cases"][0]["arithmetic_origin"]["kind"], "source");
    assert_eq!(status(reply["proposal"].as_str().unwrap())["checked"], true);
}

#[test]
fn signed_sparse_rounding_crosses_several_limb_boundaries() {
    // d = 2^128 + 1. floor((-d - 1) / d) = -2, floor((d + 1) / d) = 1.
    let divisor = "340282366920938463463374607431768211457";
    let next = "340282366920938463463374607431768211458";
    for (rhs, conclusion, valid) in [
        (next, "x - y >= 2", true),
        (next, "x - y >= 1", true),
        (next, "x - y >= 3", false),
        (next, "x + y >= 2", false),
        (next, "x >= 2", false),
        (
            "-340282366920938463463374607431768211458",
            "x - y >= -1",
            true,
        ),
        (
            "-340282366920938463463374607431768211458",
            "x - y >= 0",
            false,
        ),
    ] {
        let source = proof(
            &format!("h: {divisor}*x - {divisor}*y >= {rhs}"),
            conclusion,
            &format!("arith cut: {conclusion} by round h {divisor}"),
        );
        parse(&source).expect("control reaches replay");
        let result = status(&source);
        assert_eq!(result["checked"], valid, "{source}\n{result}");
        let inexact = source.replace(&format!("{divisor}*y"), &format!("{next}*y"));
        assert!(
            status(&inexact)["summary"]
                .as_str()
                .unwrap()
                .contains("divide each variable")
        );
    }
}
