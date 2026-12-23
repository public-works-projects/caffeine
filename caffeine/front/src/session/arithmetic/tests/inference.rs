use super::*;

fn events(data: &Value) -> Vec<String> {
    vec![
        "batch (complete 0 0 0 0)".into(),
        format!("arithmetic {data}"),
    ]
}

fn bound() -> Value {
    let mut data = traced_chain();
    data["kind"] = json!("derived_bound");
    data["rows"].as_array_mut().unwrap().pop();
    data["conclusion"] = json!({"atom":2,"negated":false});
    data
}

#[test]
fn exact_weights_establish_the_propagated_conclusion() {
    let result = suggest(&chain(), &events(&bound()), &origins(), None, |_| true).unwrap();
    assert_eq!(result.1, Some(1));
    assert_eq!(result.0.len(), 1);
    assert!(result.0[0].ends_with("by lin 1 @1, 1 hx"));
    let mut data = bound();
    data["rows"][0]["assertion"] = json!(1);
    let text = "spec hy(y: Int, z: Int) { y >= z + 2 }
postulate hy
spec demo(x: Int, y: Int, z: Int) {
    hx: x >= y + 2
    show x >= z + 4
}
proof demo {
    use hy(y, z)
    close
}";
    assert_eq!(replay_source(text, &events(&data)).unwrap().1, Some(1));
}

#[test]
fn a_mismatched_antecedent_or_conclusion_loses_event_credit() {
    let mut variants = vec![bound(); 6];
    variants[0]["rows"][0]["assertion"] = json!(2);
    variants[1]["conclusion"]["negated"] = json!(true);
    variants[2]["rows"][0]["coefficient"] = json!("-1");
    variants[3]["terms"][0][4][0][3] = json!("Real");
    variants[4]["rows"][0]["atom"] = json!(123);
    variants[5]["rows"][1]["coefficient"] = json!("1/3");
    for data in variants {
        let (_, index) = suggest(&chain(), &events(&data), &origins(), None, |_| true).unwrap();
        assert!(index.is_none(), "{data}");
    }
    let rejected = suggest(&chain(), &events(&bound()), &origins(), None, |_| false);
    assert!(rejected.is_none());
}

fn cut() -> Value {
    let name = |n: &str| json!(["app", n, 49167, "Int", []]);
    let num = |n: &str| json!(["app", n, 512, "Int", []]);
    let pair = |op: &str, kind: usize, sort: &str, x: Value, y: Value| {
        json!(["app", op, kind, sort, [x, y]])
    };
    let two_y = pair("*", 521, "Int", num("2"), name("y"));
    json!({
        "kind":"integer_cut",
        "terms":[
            pair(">=",515,"Bool",pair("+",518,"Int",name("x"),two_y.clone()),num("1")),
            pair("<=",514,"Bool",name("x"),num("0")),
            pair(">=",515,"Bool",name("y"),num("1")),
            pair(">=",515,"Bool",two_y,num("1"))
        ],
        "rows":[{"atom":0,"negated":false},{"atom":1,"negated":false}],
        "conclusion":{"atom":2,"negated":false}
    })
}

const COMBINED: &str = "spec demo(x: Int, y: Int) {
    a: x + 2*y >= 1
    b: x <= 0
    c: 2*y <= 1
    show false
}
proof demo {
    close
}";

#[test]
fn a_cut_supported_by_two_sources_requires_three_checked_steps() {
    let (proof, index) = replay_source(COMBINED, &events(&cut())).unwrap();
    assert_eq!(index, Some(1));
    assert_eq!(proof.len(), 3);
    assert!(proof[0].ends_with("by lin 1 a, 1 b"));
    assert!(proof[1].ends_with("by round working1 2"));
    assert!(proof[2].contains("false by lin"));
    assert!(proof[2].contains("2 working2"));
}

#[test]
fn one_support_rounds_directly_and_the_goal_is_never_support() {
    let text = "spec demo(y: Int) {
    h: 2*y >= 1
    show y >= 1
}
proof demo {
    close
}";
    let mut data = cut();
    data["rows"] = json!([{"atom":3,"negated":false}]);
    let (proof, index) = replay_source(text, &events(&data)).unwrap();
    assert_eq!(index, Some(1));
    assert_eq!(proof.len(), 1);
    assert!(proof[0].ends_with("by round h 2"));
    data["rows"][0]["coefficient"] = json!("1");
    assert!(replay_source(text, &events(&data)).unwrap().1.is_none());
    data["rows"] = json!([{"atom":2,"negated":true}]);
    assert!(replay_source(text, &events(&data)).unwrap().1.is_none());
}

#[test]
fn unavailable_support_or_changed_polarity_cannot_justify_the_cut() {
    let mut bad = vec![cut(); 4];
    bad[0]["rows"][0]["assertion"] = json!(99);
    bad[1]["rows"][1]["negated"] = json!(true);
    bad[2]["conclusion"]["negated"] = json!(true);
    bad[3]["terms"][2][4][0][3] = json!("Real");
    for data in bad {
        assert!(replay_source(COMBINED, &events(&data)).is_none_or(|(_, index)| index.is_none()));
    }
    assert!(replay_source(&COMBINED.replace("x <= 0", "x <= 1"), &events(&cut())).is_none());
}

#[test]
fn equality_rows_have_no_independent_polarity_bit() {
    let x = json!(["app", "x", 49167, "Int", []]);
    let y = json!(["app", "y", 49167, "Int", []]);
    let ge = |v: Value| json!(["app", ">=", 515, "Bool", [v, ["app", "1", 512, "Int", []]]]);
    let mut data = json!({
        "kind":"derived_bound", "terms":[x, y, ge(y.clone()), ge(x.clone())],
        "rows":[{"lhs":0,"rhs":1,"coefficient":"1"},
                {"atom":2,"negated":false,"coefficient":"1"}],
        "conclusion":{"atom":3,"negated":false}
    });
    let goal = obligation(
        vec![
            ("h", Expr::Eq(Box::new(name("x")), Box::new(name("y")))),
            ("k", app("ge", name("y"), number(1))),
        ],
        app("ge", name("x"), number(1)),
    );
    let from_event = |data: &Value| {
        suggest(&goal, &events(data), &[], None, |_| true)
            .unwrap()
            .1
    };
    assert_eq!(from_event(&data), Some(1));
    data["rows"][0]["negated"] = json!(true);
    assert_eq!(from_event(&data), None);
}

#[test]
fn propagation_does_not_displace_a_later_conflict() {
    let mut trace = vec![r#"arithmetic {"kind":"derived_bound","rows":[]}"#.to_owned(); 16];
    trace.push(format!("arithmetic {}", traced_chain()));
    assert_eq!(
        suggest(&chain(), &trace, &origins(), None, |_| true)
            .unwrap()
            .1,
        Some(16)
    );
}

#[test]
fn failed_conflicts_do_not_displace_a_later_bound() {
    let mut trace = vec![r#"arithmetic {"kind":"linear_conflict","rows":[]}"#.to_owned(); 16];
    trace.push(format!("arithmetic {}", bound()));
    assert_eq!(
        suggest(&chain(), &trace, &origins(), None, |_| true)
            .unwrap()
            .1,
        Some(16)
    );
}
