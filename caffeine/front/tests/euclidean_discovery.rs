//! R-ARITH-06. Discovery may propose edits, only source replay can accept them.
#![forbid(unsafe_code)]
use caffeine_discovery::Observation;
use caffeine_front::{parser::parse, service::suggest_source};
use caffeine_kernel::check;
use serde_json::Value;

fn discover(source: &str, answer: &str) -> Value {
    let text = suggest_source(source, |_| {
        Ok(Observation {
            output: format!("{answer}\n"),
            assertions: vec!["[]".into(); 3],
            ..Observation::default()
        })
    });
    let reply: Value = serde_json::from_str(&text).unwrap();
    assert_eq!(reply["status"], "open", "{text}");
    assert_eq!(reply["checked"], false);
    assert_eq!(reply["solver_failed"], false);
    reply
}

fn claim(premises: &str, goal: &str) -> String {
    format!(
        "spec bound(x: Int, d: Int) {{\n{premises}\n    show {goal}\n}}\nproof bound {{\n    close\n}}\n"
    )
}

#[track_caller]
fn replay(source: &str, count: usize) -> String {
    let reply = discover(source, "unknown");
    let proposal = reply["proposal"]
        .as_str()
        .unwrap_or_else(|| panic!("{source}"));
    let doc = parse(proposal).unwrap();
    let reports = check(&doc.decls, None).unwrap();
    assert_eq!(reports.len(), count);
    assert!(reports.iter().all(|r| r.axioms.is_empty()));
    for case in reply["cases"].as_array().unwrap() {
        assert_eq!(case["arithmetic_origin"]["kind"], "source");
        assert_eq!(case["events"], serde_json::json!([]));
    }
    assert!(!proposal.contains('$'));
    proposal.into()
}

#[test]
fn captured_examples_rediscover_without_solver_evidence() {
    assert_eq!(
        replay(include_str!("../../examples/euclidean.open.caf"), 4),
        include_str!("../../examples/euclidean.caf")
    );
    assert_eq!(
        replay(include_str!("../../examples/signed_divisor.open.caf"), 1),
        include_str!("../../examples/signed_divisor.caf")
    );
}

#[test]
fn identity_is_unguarded_and_bounds_use_exact_signs() {
    let id = "divEuclid(x, d) * d + remEuclid(x, d) = x";
    let edited = replay(&claim("    nz: not (0 = d)", id), 1);
    assert!(
        edited
            .lines()
            .any(|line| line.ends_with("by euclid identity(x, d)"))
    );
    let edited = replay(
        &claim(
            "    nz: not (d = 0)\n    pos: 0 < d",
            "remEuclid(x, d) >= 0 and remEuclid(x, d) < d",
        ),
        1,
    );
    assert_eq!(edited.matches(" from pos").count(), 2);
    let edited = replay(
        &claim("    neg: d + 1 < 0", "remEuclid(x, d + 1) < -(d + 1)"),
        1,
    );
    assert!(edited.contains("by euclid upper") && edited.contains(" from neg"));
}

#[test]
fn use_is_numbered_and_remains_a_dependency() {
    let source = "constant positive: Int
spec signed { positive > 0 }
postulate signed
spec bound(n: Int) { remEuclid(n, positive) < positive }
proof bound {
    use signed
    close
}";
    let reply = discover(source, "unknown");
    let edited = reply["proposal"].as_str().unwrap();
    assert!(edited.contains("by euclid upper(n, positive) from @1"));
    let doc = parse(edited).unwrap();
    let reports = check(&doc.decls, Some("bound")).unwrap();
    assert!(reports.iter().any(|r| r.axioms == ["signed"]));
    let without = parse(&edited.replace("    use signed\n", "")).unwrap();
    assert!(check(&without.decls, None).is_err());
}

#[test]
fn elimination_renames_only_the_needed_steps() {
    let edited = replay(&claim("    working1: d = d", "divEuclid(x, 5) * 5 <= x"), 1);
    assert!(!edited.contains("arith working1:"));
    assert!(edited.contains("arith working2:"));
    assert!(edited.contains("by euclid identity") && edited.contains("by euclid lower"));
    assert!(!edited.contains("by euclid upper"));
    assert!(edited.contains("false by lin"));
}

#[test]
fn solver_verdict_cannot_replace_a_guard_or_strengthen_a_bound() {
    for source in [
        claim("", "remEuclid(x, 0) >= 0"),
        claim("", "remEuclid(x, d) >= 0"),
        claim("    nz: not (d = 0)", "remEuclid(x, d) < d"),
        claim("    weak: d >= 0", "remEuclid(x, d) < d"),
        claim("    both: d > 0 and x = x", "remEuclid(x, d) < d"),
        claim("", "remEuclid(x, 5) + remEuclid(d, 3) <= 5"),
    ] {
        let reply = discover(&source, "unsat");
        assert!(
            reply["proposal"].is_null(),
            "{source}\n{}",
            reply["proposal"]
        );
        assert!(reply["cases"][0]["arithmetic_origin"].is_null());
    }
}
