//! Source names stay distinct from the native Euclidean operators.
#![forbid(unsafe_code)]

use caffeine_discovery::Observation;
use caffeine_front::{
    parser::parse,
    service::{check_source, describe_observation, suggest_source},
};
use serde_json::{Value, json};

fn inspect(source: &str, events: &[&str]) -> Value {
    let text = suggest_source(source, |_| {
        Ok(Observation {
            output: "unsat\n".into(),
            assertions: vec!["[]".into(); 3],
            events: events.iter().map(|event| (*event).into()).collect(),
            ..Observation::default()
        })
    });
    let reply: Value = serde_json::from_str(&text).unwrap();
    assert_eq!(reply["status"], "open", "{reply}");
    reply
}

#[test]
fn authored_functions_and_locals_coexist_with_native_division() {
    let reply = inspect(
        "function div(Int, Int) -> Int
spec collision(mod: Int) { div(mod, 2) = divEuclid(mod, 2) }
proof collision { close }",
        &[],
    );
    let case = &reply["cases"][0];
    let smt = case["smt"].as_str().unwrap();
    assert!(
        smt.contains("(declare-fun $caffeine.user.div (Int Int) Int)"),
        "{smt}"
    );
    assert!(
        smt.contains("(declare-const $caffeine.user.mod Int)"),
        "{smt}"
    );
    assert!(
        smt.contains("(= ($caffeine.user.div $caffeine.user.mod 2) (div $caffeine.user.mod 2))"),
        "{smt}"
    );
    let source = case["query"].as_str().unwrap();
    assert!(source.contains("function div(Int, Int)"), "{source}");
    assert!(source.contains("constant mod: Int"), "{source}");
    assert!(
        source.contains("divEuclid(mod, 2)") && !source.contains("$caffeine.user"),
        "{source}"
    );
}

#[test]
fn a_der_binding_uses_the_native_binder_alias_and_preserves_its_qid() {
    let reply = inspect(
        "predicate P(Int)
spec mod(div: Int) { P(divEuclid(div, 2)) }
postulate mod
spec target(n: Int) { P(divEuclid(n, 2)) }
proof target {
    allow mod
    close
}",
        &["der (mod |$caffeine.user.div| n)"],
    );
    let case = &reply["cases"][0];
    let smt = case["smt"].as_str().unwrap();
    assert!(smt.contains("(forall (($caffeine.user.div Int))"), "{smt}");
    assert!(smt.contains("(P (div $caffeine.user.div 2))"), "{smt}");
    assert!(smt.contains(":qid mod"), "{smt}");
    assert!(case["query"].as_str().unwrap().contains("forall div: Int"));
    assert_eq!(
        case["observations"][0],
        "Equality elimination · mod · div ↦ n"
    );
    let edit = reply["proposal"].as_str().expect("a replayed DER proposal");
    assert!(edit.contains("use mod(n)"), "{edit}");
    let checked: Value = serde_json::from_str(&check_source(edit)).unwrap();
    assert_eq!(checked["checked"], true, "{checked}");
}

#[test]
fn colliding_untyped_user_names_require_the_native_alias() {
    for name in ["div", "mod"] {
        let source = format!(
            "predicate P(Int)
spec fact(item: Int) {{ P(item) }}
postulate fact
spec target({name}: Int) {{ P({name}) }}
proof target {{
    allow fact
    close
}}"
        );
        let good = inspect(
            &source,
            &[&format!("der (fact item $caffeine.user.{name})")],
        );
        assert!(
            good["proposal"]
                .as_str()
                .unwrap()
                .contains(&format!("use fact({name})"))
        );
        let bad = inspect(&source, &[&format!("der (fact item {name})")]);
        assert!(bad["proposal"].is_null(), "{bad}");
    }
}

#[test]
fn constructors_and_specialized_functions_use_term_aliases() {
    let reply = inspect(
        "data Carrier = div(Int)
function mod[A](A) -> A
spec collision { mod[Carrier](div(1)) = div(2) }
proof collision { close }",
        &[],
    );
    let case = &reply["cases"][0];
    let smt = case["smt"].as_str().unwrap();
    assert!(
        smt.contains("($caffeine.user.div (|$caffeine.field.div.0| Int))"),
        "{smt}"
    );
    assert!(smt.contains("(declare-fun $caffeine.user.mod"), "{smt}");
    assert!(
        smt.contains("($caffeine.user.mod ($caffeine.user.div 1))"),
        "{smt}"
    );
    assert!(
        case["query"]
            .as_str()
            .unwrap()
            .contains("mod[Carrier](div(1))")
    );
}

#[test]
fn observations_distinguish_a_user_application_from_native_euclidean_calls() {
    let operand = json!(["app", "3", 512, "Int", []]);
    let native = json!(["app", "mod", 525, "Int", [operand, operand]]);
    let authored = json!([
        "app",
        "$caffeine.user.mod",
        49167,
        "Int",
        [operand, operand]
    ]);
    let record = json!({"kind": "rewrite", "terms": [native, authored]});
    let observation = Observation {
        output: "sat\n".into(),
        assertions: vec!["[]".into(); 3],
        events: vec![
            format!("arithmetic {record}"),
            "requested (div (mod 3 2) ($caffeine.user.mod 3 2))".into(),
        ],
        ..Observation::default()
    };
    let report = describe_observation(&observation).unwrap();
    let data = &report["typed_events"][0]["data"];
    assert_eq!(data["terms"], record["terms"]);
    assert_eq!(data["before_text"], "remEuclid(3, 3)");
    assert_eq!(data["after_text"], "mod(3, 3)");
    assert_eq!(
        report["observations"][0],
        "Integer rewrite · remEuclid(3, 3) → mod(3, 3)"
    );
    assert_eq!(
        report["observations"][1],
        "Requested · divEuclid(remEuclid(3, 2), mod(3, 2))"
    );
}

#[test]
fn retired_infix_spellings_are_rejected_with_user_functions_in_scope() {
    for operator in ["div", "mod"] {
        let source = format!(
            "function {operator}(Int, Int) -> Int
spec collision(n: Int, d: Int) {{ n {operator} d = {operator}(n, d) }}
proof collision {{ close }}"
        );
        assert!(parse(&source).is_err(), "{source}");
        let reply: Value = serde_json::from_str(&check_source(&source)).unwrap();
        assert_eq!(reply["status"], "input-error", "{reply}");
    }
}
