use super::*;

const TWICE: &str = include_str!("../../../examples/twice.caf");
const OPEN: &str = include_str!("../../../examples/twice.open.caf");

fn check(text: &str) -> Value {
    serde_json::from_str(&check_source(text)).unwrap()
}

#[test]
fn reply_matches_the_submitted_text() {
    let accepted = check(TWICE);
    assert_eq!(accepted["checked"], true);
    assert_eq!(accepted["theorems"][0]["name"], "twice");
    let open = check(&TWICE.replace("    use step(f(a))\n", ""));
    assert_eq!(open["checked"], false);
    assert_eq!(open["status"], "open");
    assert_eq!(open["error"]["theorem"], "twice");
    let assignment = &open["error"]["assignment"];
    assert_eq!(assignment["truncated"], false);
    assert!(
        assignment["values"]
            .as_array()
            .unwrap()
            .contains(&json!({"term": "P(f(f(a)))", "value": false}))
    );
}

#[test]
fn kind_is_independent_of_message_text() {
    let diagnostic = caffeine_kernel::syntax::Pos::default().error("open goal");
    let rejected = rejected(CheckFailure::Rejected(diagnostic));
    assert_eq!(rejected["status"], "input-error");
    assert_eq!(check("?")["status"], "input-error");
    let invalid = suggest_source("?", |_| panic!("invalid input reached the solver"));
    let reply: Value = serde_json::from_str(&invalid).unwrap();
    assert_eq!(reply["checked"], false);
    assert!(reply["error"].is_string());
}

#[test]
fn host_failure_cannot_close_the_document() {
    let answer = suggest_source(OPEN, |_| Err("worker stopped".into()));
    let reply: Value = serde_json::from_str(&answer).unwrap();
    assert_eq!(reply["cases"][0]["notes"][0], "worker stopped");
    assert_eq!(reply["cases"][0]["solver_result"], Value::Null);
    assert_eq!(reply["cases"][0]["solver"], "");
    assert_eq!(reply["solver_failed"], true);
    assert_eq!(reply["checked"], false);
    assert_eq!(reply["proposal"], Value::Null);
}

#[test]
fn query_verdict_is_advisory_and_keeps_the_reported_reason() {
    for (statistics, text, answer, reason) in [
        ("unsat\n", "Z3 thinks the goal follows", "unsat", None),
        ("sat\n", "Z3 thinks the goal can fail", "sat", None),
        (
            "unknown\n(:rlimit-count 9)\n",
            "Z3 could not decide",
            "unknown",
            None,
        ),
        (
            "unknown\n:reason-unknown resource limits reached\n(:rlimit-count 99)\n",
            "Z3 could not decide",
            "unknown",
            Some("resource limits reached"),
        ),
    ] {
        let result = suggest_source(OPEN, |_| {
            Ok(Observation {
                output: statistics.into(),
                assertions: vec!["[]".into(); 3],
                ..Observation::default()
            })
        });
        let reply: Value = serde_json::from_str(&result).unwrap();
        let case = &reply["cases"][0];
        assert_eq!(case["solver"], text);
        assert_eq!(
            case["solver_result"],
            json!({"answer": answer, "reason_unknown": reason})
        );
        assert_eq!(case["statistics"], statistics);
        assert_eq!(reply["solver_failed"], false);
        assert_eq!(reply["checked"], false);
        assert_eq!(reply["proposal"], Value::Null);
    }
}

#[test]
fn pending_assumptions_are_transitive_and_keep_their_warning() {
    let src = "spec goal() { false }
proof goal {
    use middle
    close
}
spec middle() { false }
proof middle {
    use gap
    close
}
spec gap() { false }
todo gap
spec independent() { true }
proof independent { close }";
    let result = check(src);
    assert_eq!(result["checked"], true);
    assert_eq!(result["status"], "checked");
    assert!(result["warnings"][0].as_str().unwrap().contains("todo gap"));
    assert_eq!(result["assumptions"]["goal"]["todo"], json!(["gap"]));
    assert_eq!(result["assumptions"]["independent"]["todo"], json!([]));
    let doc = parser::parse(src).unwrap();
    assert!(check_detailed(&doc.decls, Some("goal")).is_ok());
    assert!(check_detailed(&doc.decls, Some("gap")).is_err());
    assert!(check_detailed(&doc.decls, Some("independent")).is_ok());
    let result = check(&src.replace("todo gap", "postulate gap"));
    assert_eq!(result["checked"], true);
    assert_eq!(result["assumptions"]["goal"]["postulates"], json!(["gap"]));
    assert_eq!(result["todo"], json!([]));
}

#[test]
fn unused_pending_work_is_visible_in_a_checked_file() {
    let result = check("spec x() { false }\ntodo x\nspec ok() { true }\nproof ok { close }");
    assert_eq!(result["status"], "checked");
    assert_eq!(result["todo"], json!(["x"]));
}

#[test]
fn circular_claims_cannot_be_assumed() {
    let src = "spec a() { false }\nproof a {\n    use b\n    close }\nspec b() { false }\nproof b {\n    use a\n    close }";
    let result = check(src);
    assert_eq!(result["checked"], false);
    assert!(result["summary"].as_str().unwrap().contains("cycle"));
}

#[test]
fn a_redundant_allow_warns_without_invalidating_a_proof() {
    let result = check(
        "spec unused { false }\npostulate unused\nspec ok { true }\nproof ok {\n    allow unused\n    close\n}",
    );
    assert_eq!(result["checked"], true);
    assert!(
        result["warnings"][0]
            .as_str()
            .unwrap()
            .contains("allow unused is not needed by this proof")
    );
}

#[test]
fn todo_alone_is_an_assumption_and_its_statement_must_typecheck() {
    let result = check("spec gap { false }\ntodo gap");
    assert_eq!(result["checked"], true);
    assert_eq!(result["theorems"], json!([]));
    assert_eq!(result["todo"], json!(["gap"]));
    assert_eq!(
        check("spec gap { missing }\ntodo gap")["status"],
        "input-error"
    );
}

#[test]
fn allow_warnings_respect_arm_scope_and_exact_equation_names() {
    let source = "data N = Z | S(N)
def f(n: N) -> N { f(n) = n }
rule f_other() { true }
theorem t(n: N) {
    show n = n
    allow f
    induction n {
        Z {
            allow f_other
            close
        }
        S(x) {
            use f_other
            close
        }
    }
}";
    let result = check(source);
    assert_eq!(result["checked"], true);
    let warnings = result["warnings"].as_array().unwrap();
    assert_eq!(warnings.len(), 2);
    assert!(warnings[0].as_str().unwrap().contains("allow f is"));
    assert!(warnings[1].as_str().unwrap().contains("allow f_other is"));
}
