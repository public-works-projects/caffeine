#![forbid(unsafe_code)]

use caffeine_front::service::scope_source;
use serde_json::{Value, json};

fn before(source: &str, marker: &str) -> Value {
    let point = source.rfind(marker).expect("cursor marker");
    let reply: Value = serde_json::from_str(&scope_source(source, point)).unwrap();
    assert_eq!(reply["status"], "scope", "{reply}");
    reply
}

fn binding(source: &str, marker: &str, name: &str, sort: &str) -> Value {
    let start = source.find(marker).unwrap() + marker.find(name).unwrap();
    json!({"name":name, "sort":sort, "span":{"start":start, "end":start + name.len()}})
}

#[test]
fn rose_fields_are_specialized_and_stay_in_their_own_branch() {
    let s = include_str!("../../examples/rose.caf");
    let f = binding(s, "f: List[Tree]) { copyForest", "f", "List[Tree]");
    let t = binding(s, "t, r) {\n            use copyForest", "t", "Tree");
    let r = binding(s, "t, r) {\n            use copyForest", "r", "List[Tree]");
    assert_eq!(before(s, "match f")["bindings"], json!([f]));
    assert_eq!(before(s, "use copyForest(Nil")["bindings"], json!([]));
    for marker in ["Cons(t, r) {", "use forestIdentity(r)"] {
        assert_eq!(before(s, marker)["bindings"], json!([t, r]));
    }
    assert_eq!(before(s, "close")["bindings"], json!([f]));
}

#[test]
fn parameters_and_successful_witnesses_get_only_the_binder_token() {
    let s = "spec choose { exists x: Int. exists y: Bool. x = x and y }
postulate choose
proof example {
    use choose with λ, β
    .
    if β {
        use choose with a, b
    }
    close
}
spec example[T](π: T) {
    constant n: Int
    show true
}"
    .replace('\n', "\r\n");
    let pi = binding(&s, "π: T", "π", "T");
    let n = binding(&s, "n: Int", "n", "Int");
    let x = binding(&s, "λ, β", "λ", "Int");
    let y = binding(&s, "λ, β", "β", "Bool");
    let a = binding(&s, "a, b", "a", "Int");
    let b = binding(&s, "a, b", "b", "Bool");
    assert_eq!(before(&s, "λ, β")["bindings"], json!([pi, n]));
    assert_eq!(before(&s, "if β")["bindings"], json!([x, y, pi, n]));
    assert_eq!(before(&s, "    }")["bindings"], json!([x, y, a, b, pi, n]));
    assert_eq!(before(&s, "close")["bindings"], json!([x, y, pi, n]));
}

#[test]
fn a_failed_witness_list_cannot_move_a_span_or_publish_a_partial_name() {
    let s = "spec choose { exists x: Int. exists y: Int. x = y }
postulate choose
spec test(n: Int) { true }
proof test {
    use choose with a, n
    close
}";
    let state = before(s, "close");
    assert!(state["error"].is_string(), "{state}");
    assert_eq!(state["bindings"], json!([binding(s, "n: Int", "n", "Int")]));
}

#[test]
fn a_witness_can_reuse_the_removed_scrutinee_name() {
    let s = "data Unit = Mk
spec choose { exists n: Int. n = n }
postulate choose
spec test(x: Unit) { true }
proof test {
    match x {
        Mk {
            use choose with x
            close
        }
    }
}";
    assert_eq!(before(s, "use choose")["bindings"], json!([]));
    let after = before(s, "close");
    assert!(after["error"].is_null(), "{after}");
    assert_eq!(after["bindings"], json!([binding(s, "with x", "x", "Int")]));
    assert_eq!(
        before(s, "}")["bindings"],
        json!([binding(s, "x: Unit", "x", "Unit")])
    );
}
