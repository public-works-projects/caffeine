use caffeine_front::service::scope_source;
use serde_json::{Value, json};

fn at(source: &str, byte: usize) -> Value {
    serde_json::from_str(&scope_source(source, byte)).unwrap()
}

fn before(source: &str, text: &str) -> Value {
    at(source, source.find(text).unwrap())
}

fn after(source: &str, text: &str) -> Value {
    at(source, source.find(text).unwrap() + text.len())
}

fn span(source: &str, text: &str) -> Value {
    let start = source.find(text).unwrap();
    json!({"start": start, "end": start + text.len()})
}

fn facts(reply: &Value) -> &[Value] {
    assert_eq!(reply["status"], "scope", "{reply}");
    reply["facts"].as_array().unwrap()
}

fn kinds(reply: &Value) -> Vec<&str> {
    facts(reply)
        .iter()
        .map(|row| row["kind"].as_str().unwrap())
        .collect()
}

#[test]
fn mixed_steps_have_half_open_source_spans_and_keep_source_order() {
    let source = "spec bound(x: Int) { x >= 0 }
postulate bound
spec demo(x: Int) {
    hyp: x >= -1
    show x >= 0
}
proof demo {
    allow bound
    use bound(x)
    arith derived: x >= 0 by lin 1 @1
    use bound(x + 1)
    close
}";
    let arithmetic = "arith derived: x >= 0 by lin 1 @1";
    let inside = at(source, source.find(arithmetic).unwrap() + 8);
    assert_eq!(inside["spec"], "demo");
    assert_eq!(inside["path"], json!([]));
    assert_eq!(inside["span"], span(source, arithmetic));
    assert_eq!(inside["error"], Value::Null);
    assert_eq!(kinds(&inside), ["premise", "use"]);
    assert_eq!(inside["facts"][0]["label"], "hyp");
    assert_eq!(inside["facts"][0]["span"], span(source, "hyp: x >= -1"));
    assert_eq!(inside["facts"][1]["span"], span(source, "use bound(x)"));
    assert_eq!(inside["goals"][0]["kind"], "goal");
    assert!(inside["goals"][0]["text"].as_str().unwrap().contains("x"));
    assert_eq!(
        inside["allows"],
        json!([{"name": "bound", "span": span(source, "allow bound")}])
    );
    let following = after(source, arithmetic);
    assert_eq!(kinds(&following), ["premise", "use", "arithmetic"]);
    assert_eq!(following["facts"][2]["label"], "derived");
    assert_eq!(following["facts"][2]["span"], span(source, arithmetic));
    assert_eq!(following["facts"][2]["local_to_goal"], false);
    let done = after(source, "use bound(x + 1)");
    assert_eq!(kinds(&done), ["premise", "use", "arithmetic", "use"]);
    assert_eq!(done["facts"][3]["span"], span(source, "use bound(x + 1)"));
    assert!(done.get("checked").is_none());
}

#[test]
fn arithmetic_privacy_follows_transitive_goal_dependencies() {
    let source = "spec demo(x: Int) { x >= 0 }
proof demo {
    arith assumed: x < 0 by lin 1 @goal
    arith inherited: x < 0 by lin 1 assumed
    arith independent: x = x by norm
    close
}";
    let scope = before(source, "close");
    assert_eq!(scope["error"], Value::Null);
    let marks: Vec<_> = facts(&scope)
        .iter()
        .map(|row| {
            (
                row["label"].as_str().unwrap(),
                row["local_to_goal"].as_bool().unwrap(),
            )
        })
        .collect();
    assert_eq!(
        marks,
        [
            ("assumed", true),
            ("inherited", true),
            ("independent", false)
        ]
    );
}

#[test]
fn rejected_step_and_later_cursor_return_the_pre_state() {
    let source = "spec bound(x: Int) { x >= 0 }
postulate bound
spec demo(x: Int) { x >= 1 }
proof demo {
    use bound(x)
    arith broken: x >= 0 by lin 1 @2
    use bound(x + 1)
    close
}";
    let bad = "arith broken: x >= 0 by lin 1 @2";
    let before = before(source, bad);
    assert_eq!(before["error"], Value::Null);
    assert_eq!(kinds(&before), ["use"]);
    let after = after(source, bad);
    assert_eq!(after["facts"], before["facts"]);
    assert_eq!(after["goals"], before["goals"]);
    assert!(after["error"].as_str().unwrap().contains("@2"));
    let later = at(
        source,
        source.find("use bound(x + 1)").unwrap() + "use bound(x + 1)".len(),
    );
    assert_eq!(later["facts"], before["facts"]);
    assert_eq!(later["error"], after["error"]);
    assert_eq!(later["error_span"], span(source, bad));
}

#[test]
fn constructor_arms_have_distinct_goals_and_offers() {
    let source = "data Nat = Zero | Succ(Nat)
spec shared(n: Nat) { n = n }
postulate shared
spec here(n: Nat) { n = n }
postulate here
spec demo(n: Nat) { n = n }
proof demo {
    allow shared
    induction n {
        Zero {
            allow here
            use here(Zero)
            close
        }
        Succ(m) with ih {
            use ih
            close
        }
    }
}";
    let zero = after(source, "use here(Zero)");
    assert_eq!(zero["path"], json!(["Zero"]));
    assert_eq!(kinds(&zero), ["use"]);
    assert!(zero["goals"][0]["text"].as_str().unwrap().contains("Zero"));
    assert_eq!(
        zero["allows"],
        json!([
            {"name": "shared", "span": span(source, "allow shared")},
            {"name": "here", "span": span(source, "allow here")}
        ])
    );
    let succ = before(source, "use ih");
    assert_eq!(succ["path"], json!(["Succ"]));
    assert_eq!(kinds(&succ), ["induction"]);
    assert_eq!(succ["facts"][0]["label"], "ih");
    assert_eq!(succ["facts"][0]["span"], span(source, "Succ(m) with ih"));
    assert!(succ["goals"][0]["text"].as_str().unwrap().contains("Succ"));
    assert_eq!(
        succ["allows"],
        json!([{"name": "shared", "span": span(source, "allow shared")}])
    );
    let after_close = after(source, "close");
    assert_eq!(after_close["path"], json!(["Zero"]));
    assert_eq!(after_close["goals"], json!([]));
}

#[test]
fn utf8_boundaries_and_parse_errors_are_explicit() {
    let source = "spec α() { true }\nproof α { close }";
    assert_eq!(at(source, 0)["status"], "outside");
    assert_eq!(at(source, source.len())["status"], "outside");
    let inside = before(source, "close");
    assert_eq!(inside["status"], "scope");
    assert_eq!(inside["spec"], "α");
    assert_eq!(inside["span"], span(source, "close"));
    for invalid in [source.find('α').unwrap() + 1, source.len() + 1, usize::MAX] {
        let reply = at(source, invalid);
        assert_eq!(reply["status"], "unavailable");
        assert!(reply["error"].is_string());
    }
    let invalid = "proof missing { close }";
    let reply = at(invalid, 0);
    assert_eq!(reply["status"], "unavailable");
    assert!(reply["error"].as_str().unwrap().contains("missing"));
}

#[test]
fn an_open_sibling_never_contributes_facts_to_a_closed_arm_or_its_parent() {
    let src = "data N = Z | S(N)
spec example(n: N) { n = n }
proof example {
    induction n {
        Z { use missing }
        S(k) with ih { close }
    }
}";
    let good = after(src, "with ih { close");
    assert_eq!(kinds(&good), ["induction"]);
    assert_eq!(good["goals"], json!([]));
    assert!(good["error"].is_null());
    let parent = at(src, src.rfind('}').unwrap());
    assert!(facts(&parent).is_empty());
    assert_eq!(parent["goals"].as_array().unwrap().len(), 1);
    assert!(
        parent["goals"][0]["text"]
            .as_str()
            .unwrap()
            .starts_with("Z:")
    );
    assert!(parent["error"].as_str().unwrap().contains("missing"));
}

#[test]
fn a_partly_introduced_witness_is_never_visible() {
    let src = "spec choose { exists x: Int. exists y: Int. x = y }
postulate choose
spec test { true }
proof test {
    use choose with a, a
    close
}";
    let bad = before(src, "close");
    assert!(facts(&bad).is_empty());
    assert!(bad["error"].as_str().unwrap().contains("already in scope"));
}

#[test]
fn an_anonymous_premise_has_an_origin_without_an_internal_label() {
    let src = "spec demo(n: Int) {
    n = n
    show true
}
proof demo { close }";
    let state = before(src, "close");
    let first = &facts(&state)[0];
    assert!(first["label"].is_null());
    assert_eq!(first["span"], span(src, "n = n"));
}

#[test]
fn focus_covers_the_enclosing_proof_or_arm_independently_of_the_active_line() {
    let src = "// λ\r\ndata N = Z | S(N)\r\nspec demo(n: N) { n = n }\r\nproof demo {
    match n {
        Z { close }
        S(k) {
            close k = k
        }
    }
    close
}";
    let root = &src[src.find("proof demo").unwrap()..];
    let arm = "S(k) {\n            close k = k\n        }";
    let step = "close k = k";
    for pos in ["proof demo", "match n", "close\n}"] {
        let point = before(src, pos);
        assert_eq!(point["path"], json!([]));
        assert_eq!(point["scope_span"], span(src, root));
    }
    let line = before(src, step);
    assert_eq!(line["span"], span(src, step));
    for at in [
        line,
        before(src, "S(k)"),
        before(src, "}\n    }\n    close"),
    ] {
        assert_eq!(at["path"], json!(["S"]));
        assert_eq!(at["scope_span"], span(src, arm));
    }
    let gap = after(src, step);
    assert_eq!(gap["scope_span"], span(src, arm));
    assert_eq!(gap["span"]["start"], gap["span"]["end"]);
}

#[test]
fn unavailable_scope_locates_the_bad_token_even_on_a_unicode_line() {
    let source = "spec t(λ: Int) { true }\r\nproof t { use λ(%) }";
    let reply = before(source, "use");
    assert_eq!(reply["status"], "unavailable");
    assert_eq!(reply["error_span"], span(source, "%"));
}
