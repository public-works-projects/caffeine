use caffeine_front::service::{check_source, scope_source};
use serde_json::{Value, json};

fn at(source: &str, offset: usize) -> Value {
    let reply: Value = serde_json::from_str(&scope_source(source, offset)).unwrap();
    assert_eq!(reply["status"], "scope", "{reply}");
    reply
}

fn span(start: usize, text: &str) -> Value {
    json!({"start":start,"end":start + text.len()})
}

const COUNT: &str = "predicate Note(Int)
spec mark(x: Int) { Note(x) }
postulate mark
spec count(n: Int) {
    bound: 0 <= n
    show n = n
}
proof count {
    decreases n
    arith floor: 0 <= n by lin 1 bound
    arith smaller: n - 1 < n by norm
    use count(
        n - 1 // λ
    )
    use mark(n)
    close
}";

#[test]
fn a_decrease_targets_the_whole_use_and_preserves_the_result_and_prior_facts() {
    let call = "use count(\n        n - 1 // λ\n    )";
    let start = COUNT.find(call).unwrap();
    let before = at(COUNT, start - 1);
    assert_eq!(before["goals"], json!([{"kind":"goal","text":"(n = n)"}]));
    assert!(before["error_span"].is_null());
    let active = at(COUNT, start);
    let inside = at(COUNT, COUNT.find('λ').unwrap());
    for point in [&active, &inside] {
        assert_eq!(point["goals"], active["goals"]);
        assert_eq!(point["span"], span(start, call));
        assert!(point["error"].is_null());
        assert!(point["error_span"].is_null());
    }
    let decrease = &active["goals"][0];
    assert_eq!(decrease["kind"], "decrease", "{active}");
    assert_eq!(decrease["span"], span(start, call));
    assert!(decrease["arm"].is_null());
    let claim = decrease["text"].as_str().unwrap();
    assert!(
        claim.contains("0 <= n") && claim.contains("< n") && claim.contains("and"),
        "{claim}"
    );
    assert_eq!(active["goals"][1], before["goals"][0]);
    for offset in [
        start + call.len(),
        COUNT.find("use mark(n)").unwrap(),
        COUNT.rfind('}').unwrap(),
    ] {
        let blocked = at(COUNT, offset);
        assert_eq!(blocked["facts"], before["facts"]);
        assert_eq!(blocked["goals"], active["goals"]);
        assert!(blocked["error"].is_string());
        assert_eq!(blocked["error_span"], span(start, call));
    }

    let checked = format!("{}close {claim}\n    {}", &COUNT[..start], &COUNT[start..]);
    let reply: Value = serde_json::from_str(&check_source(&checked)).unwrap();
    assert_eq!(reply["checked"], true, "{checked}\n{reply}");
    let ready = at(&checked, checked.find(call).unwrap());
    assert_eq!(ready["goals"], before["goals"]);
    assert!(ready["error_span"].is_null());
}

#[test]
fn guarded_and_constructor_joins_report_each_blocked_use_without_joining_arm_facts() {
    let common = "data Side = Left | Right
spec visit(n: Int, side: Side) { n = n }
proof visit {
    decreases n
";
    let guarded_uses = ["use visit(n - 1, side)", "use visit(n - 2, side)"];
    let [left, right] = guarded_uses;
    let guarded = format!("{common}    if n = 0 {{ {left} }} else {{ {right} }}\n    close\n}}");
    let matched_uses = ["use visit(n - 1, Left)", "use visit(n - 2, Right)"];
    let [left, right] = matched_uses;
    let matched = format!(
        "{common}    match side {{\n        Left {{ {left} }}\n        Right {{ {right} }}\n    }}\n    close\n}}"
    );
    for (source, arms, calls) in [
        (&guarded, ["if", "else"], guarded_uses),
        (&matched, ["Left", "Right"], matched_uses),
    ] {
        for (arm, use_line) in arms.iter().zip(calls) {
            let start = source.find(use_line).unwrap();
            let inside = at(source, start);
            assert_eq!(inside["path"], json!([arm]));
            assert_eq!(inside["goals"][0]["kind"], "decrease", "{inside}");
            assert_eq!(inside["goals"][0]["span"], span(start, use_line));
            assert!(inside["error"].is_null());
        }
        let joined = at(source, source.rfind('}').unwrap());
        assert_eq!(joined["path"], json!([]), "{joined}");
        assert_eq!(joined["facts"], json!([]), "{joined}");
        assert_eq!(joined["goals"].as_array().unwrap().len(), 4, "{joined}");
        for (index, (arm, use_line)) in arms.iter().zip(calls).enumerate() {
            let decrease = &joined["goals"][index];
            assert_eq!(decrease["kind"], "decrease");
            assert_eq!(decrease["arm"], *arm);
            assert_eq!(
                decrease["span"],
                span(source.find(use_line).unwrap(), use_line)
            );
            assert_eq!(joined["goals"][index + 2]["kind"], "goal");
        }
        let first = calls[0];
        assert_eq!(
            joined["error_span"],
            span(source.find(first).unwrap(), first)
        );
    }
}

#[test]
fn a_blocked_common_use_does_not_expose_guard_facts_inside_an_arm() {
    let source = "spec shared(n: Int) { n = n }
proof shared {
    decreases n
    use shared(n - 1)
    if n = 0 { close } else { close }
}";
    let call = "use shared(n - 1)";
    let start = source.find(call).unwrap();
    let child = at(source, source.find("close").unwrap());
    assert_eq!(child["path"], json!(["if"]));
    assert_eq!(child["facts"], json!([]), "{child}");
    assert_eq!(child["goals"][0]["kind"], "decrease");
    assert!(child["goals"][0]["arm"].is_null());
    assert_eq!(child["goals"][0]["span"], span(start, call));
    assert_eq!(child["error_span"], span(start, call));
}

#[test]
fn an_earlier_open_statement_takes_priority_over_a_recursive_use() {
    let call = COUNT.find("use count(").unwrap();
    let line = "close Note(n)";
    let source = format!("{}{line}\n    {}", &COUNT[..call], &COUNT[call..]);
    let reply = at(&source, source.find("use count(").unwrap());
    assert_eq!(reply["goals"][0]["kind"], "statement");
    assert_eq!(reply["goals"][1]["kind"], "goal");
    assert_eq!(reply["goals"].as_array().unwrap().len(), 2, "{reply}");
    assert_eq!(reply["error_span"], span(source.find(line).unwrap(), line));
}

#[test]
fn a_blocked_use_before_a_child_check_preserves_the_childs_private_boundary() {
    let source = "spec local(n: Int) { n >= 0 }
proof local {
    decreases n
    arith outer: n < 0 by lin 1 @goal
    if n = 0 {
        use local(n - 1)
        close n = n
        close
    } else { close }
}";
    let call = "use local(n - 1)";
    let start = source.find(call).unwrap();
    let active = at(source, start);
    let after = at(source, start + call.len());
    for state in [&active, &after] {
        assert_eq!(state["goals"][0]["kind"], "decrease", "{state}");
        assert_eq!(
            state["goals"][1],
            json!({"kind":"statement","text":"(n = n)","check_index":0})
        );
        assert_eq!(state["goals"][2]["kind"], "goal");
        let facts = state["facts"].as_array().unwrap();
        assert_eq!(facts.len(), 1, "{state}");
        assert_eq!(facts[0]["kind"], "guard");
    }
    assert!(active["error_span"].is_null());
    assert_eq!(after["error_span"], span(start, call));
}
