//! R-ARITH-07. The solver supplies candidates only. Always recheck the edit.
#![forbid(unsafe_code)]
use caffeine_discovery::Observation;
use caffeine_front::service::{check_source, suggest_source};
use serde_json::{Value, json};

const HALF: &str = include_str!("../../examples/real.open.caf");

fn run(source: &str, data: Option<Value>, answer: &str) -> Value {
    let response = suggest_source(source, |_| {
        Ok(Observation {
            output: format!("{answer}\n"),
            assertions: vec!["[]".into(); 3],
            events: data.iter().map(|d| format!("arithmetic {d}")).collect(),
            ..Observation::default()
        })
    });
    let result: Value = serde_json::from_str(&response).unwrap();
    assert_eq!(result["checked"], false, "{response}");
    if let Some(proof) = result["proposal"].as_str() {
        let checked: Value = serde_json::from_str(&check_source(proof)).unwrap();
        assert_eq!(checked["checked"], true, "{proof}");
    }
    result
}

#[test]
fn source_elimination_preserves_real_strictness_and_denominators() {
    for text in [
        HALF.to_owned(),
        HALF.replace("1.0", "divReal(-1.0, 3.0)"),
        HALF.replace("1.0", "0.125"),
        HALF.replace("x - y >", "x - y >=")
            .replace("show x >", "show x >="),
        "spec dec { 0.1 + 0.2 = 0.3 }\nproof dec { close }".into(),
    ] {
        let result = run(&text, None, "unknown");
        assert!(result["proposal"].is_string(), "{text}\n{result}");
        assert_eq!(result["cases"][0]["arithmetic_origin"]["kind"], "source");
    }
    for text in [
        HALF.replace("x - y >","x - y >="),
        "spec gap(x: Real) {\n    pos: x > 0.0\n    show x >= 1.0\n}\nproof gap { close }".into(),
        "spec gap(x: Real) {\n    left: x > 0.0\n    right: x < 1.0\n    show false\n}\nproof gap { close }".into(),
    ] {
        assert!(run(&text,None,"unsat")["proposal"].is_null(),"{text}");
    }
}

fn observed() -> Value {
    let real = |x: &str| json!(["app", x, 49167, "Real", []]);
    let value = |x: &str| json!(["app", x, 512, "Real", []]);
    let sum = |x: Value, y: Value| json!(["app", "+", 518, "Real", [x, y]]);
    let product = |x: Value, y: Value| json!(["app", "*", 521, "Real", [x, y]]);
    json!({
        "kind":"linear_conflict",
        "terms":[
            ["app",">=",515,"Bool",[sum(real("x"),real("y")),value("1")]],
            ["app","<=",514,"Bool",[real("x"),value("1")]],
            ["app","<=",514,"Bool",[sum(real("x"),product(value("-1"),real("y"))),value("1")]]
        ],
        "rows":[
            {"coefficient":"1/2","atom":0,"negated":false,"assertion":0},
            {"coefficient":"1","atom":1,"negated":false},
            {"coefficient":"1/2","atom":2,"negated":true}
        ]
    })
}

#[test]
fn observed_halves_reconstruct_a_checked_direct_bound() {
    let result = run(HALF, Some(observed()), "unsat");
    assert_eq!(
        result["cases"][0]["arithmetic_origin"]["kind"], "solver",
        "{result}"
    );
    assert!(
        result["proposal"]
            .as_str()
            .unwrap()
            .contains("by lin divReal(1.0, 2.0) hx, divReal(1.0, 2.0) hy")
    );
}

#[test]
fn altered_or_ambiguous_events_cannot_take_credit_for_source_search() {
    let original = observed();
    for (path, v) in [
        ("/terms/0/4/1/3", json!("Int")),
        ("/terms/2/2", json!(515)),
        ("/rows/0/coefficient", json!("-1/2")),
        ("/rows/0/assertion", json!(1)),
        ("/rows/1/coefficient", json!("3/2")),
        ("/rows/2/negated", json!(false)),
    ] {
        let mut changed = original.clone();
        *changed.pointer_mut(path).unwrap() = v;
        let result = run(HALF, Some(changed), "unsat");
        assert_eq!(
            result["cases"][0]["arithmetic_origin"]["kind"], "source",
            "{path}"
        );
    }
    let ambiguous = HALF.replace("    hy:", "    repeated: x - y > 1.0\n    hy:");
    let result = run(&ambiguous, Some(original), "unsat");
    assert_eq!(result["cases"][0]["arithmetic_origin"]["kind"], "source");
}
