#![forbid(unsafe_code)]
use caffeine_discovery::Observation;
use caffeine_front::service::{check_source, suggest_source};
use serde_json::{Value, json};

#[test]
fn comparison_outcomes_enter_queries_with_their_actual_polarity() {
    let source = "predicate P(Int, Int)
spec demo(x: Int, y: Int) { P(x, y) }
proof demo {
    match compare(x, y) {
        Greater { }
        Less { }
        Equal { }
    }
    close
}";
    let expected = [
        ("Greater", "(< y x)", "(y < x)"),
        ("Less", "(< x y)", "(x < y)"),
        ("Equal", "(= x y)", "(x = y)"),
    ];
    let mut count = 0;
    let result = suggest_source(source, |query| {
        let facts = query
            .lines()
            .filter(|s| s.starts_with("(assert "))
            .collect::<Vec<_>>();
        assert!(facts[0].contains(":qid compare_eq"));
        assert_eq!(
            &facts[1..],
            [
                format!("(assert (= (compare x y) {}))", expected[count].0),
                format!("(assert {})", expected[count].1),
                "(assert (not (P x y)))".into()
            ]
        );
        count += 1;
        // No evidence supports the goal. Even a positive solver verdict
        // in every outcome must leave the submitted proof Open.
        Ok(Observation {
            output: "unsat\n".into(),
            assertions: vec!["[]".into(); 3],
            ..Observation::default()
        })
    });
    let result: Value = serde_json::from_str(&result).unwrap();
    assert_eq!(count, 3, "{result}");
    assert_eq!(result["checked"], false);
    assert!(result["proposal"].is_null());
    for (i, (name, _, displayed)) in expected.iter().enumerate() {
        let case = &result["cases"][i];
        assert_eq!(case["name"], *name);
        assert!(case["query"].as_str().unwrap().contains(displayed));
        assert_eq!(case["origins"][0], "Checked definition · compare_eq");
        assert_eq!(case["origins"][1], format!("Constructor · {name}"));
        assert_eq!(case["origins"][2], format!("Checked comparison · {name}"));
    }
    let reply: Value = serde_json::from_str(&check_source(source)).unwrap();
    assert_eq!(reply["error"]["case"], json!("Greater"));
    assert_eq!(reply["error"]["other_arms"][0]["case"], "Less");
    assert_eq!(reply["error"]["other_arms"][1]["case"], "Equal");
}
