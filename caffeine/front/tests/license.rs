#![forbid(unsafe_code)]

use caffeine_front::service::scope_source;
use serde_json::{Value, json};

const EXAMPLE: &str = "predicate P(Int)
spec mark(n: Int) { P(n) }
postulate mark
spec count(n: Int) {
    bound: 0 <= n
    show n = n
}
proof count {
    decreases n
    arith smaller: n - 1 < n by norm // λ
    close 0 <= n
    close n - 1 < n and
        0 <= n
    close 0 <= n and n - 1 < n
    use count(n - 1)
    use mark(n)
    close
}";
const CALL: &str = "use count(n - 1)";
const CLAIMS: &str = "    close n - 1 < n and\n        0 <= n\n    close 0 <= n and n - 1 < n\n";
const DIRECT_END: &str = "    use count(n - 1)\n    use mark(n)\n    close";

fn at(source: &str, offset: usize) -> Value {
    let reply: Value = serde_json::from_str(&scope_source(source, offset)).unwrap();
    assert_eq!(reply["status"], "scope", "{reply}");
    reply
}

fn uses(scope: &Value) -> Vec<&Value> {
    scope["facts"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|fact| fact["kind"] == "use")
        .collect()
}

fn span(source: &str, line: &str) -> Value {
    let start = source.find(line).unwrap();
    json!({"start": start, "end": start + line.len()})
}

#[test]
fn the_first_matching_statement_supplies_its_whole_span() {
    let src = EXAMPLE.replace('\n', "\r\n");
    let claim = "close n - 1 < n and\r\n        0 <= n";
    let scope = at(&src, src.rfind("close").unwrap());
    let [count, mark] = uses(&scope).try_into().unwrap();
    assert_eq!(count["use_name"], "count");
    assert_eq!(count["licensed_by"], span(&src, claim));
    assert_eq!(mark["use_name"], "mark");
    assert_eq!(mark["licensed_by"], Value::Null);
    assert!(scope["error"].is_null(), "{scope}");
}

#[test]
fn neither_a_future_whole_statement_nor_an_earlier_component_licenses_the_use() {
    let src = EXAMPLE
        .replace(CLAIMS, "")
        .replace(CALL, &format!("{CALL}\n{CLAIMS}"));
    let scope = at(&src, src.find(CALL).unwrap() + CALL.len());
    assert!(uses(&scope).is_empty(), "{scope}");
    assert_eq!(scope["goals"][0]["kind"], "decrease");
}

#[test]
fn private_arithmetic_does_not_supply_a_license() {
    let src = "spec down(n: Int) { n < 0 }
proof down {
    decreases n
    arith hidden: 0 <= n by lin 1 @goal
    arith smaller: n - 1 < n by norm
    use down(n - 1)
    close
}";
    let scope = at(src, src.rfind("close").unwrap());
    assert!(uses(&scope).is_empty(), "{scope}");
    assert_eq!(scope["goals"][0]["kind"], "decrease");
    let private = &scope["facts"][0];
    assert_eq!(private["label"], "hidden");
    assert_eq!(private["local_to_goal"], true);
    assert!(private.get("licensed_by").is_none());
}

#[test]
fn the_shared_prefix_statement_can_license_a_use_in_each_child() {
    let src = EXAMPLE.replace(
        DIRECT_END,
        "    if P(n) {
        use count(n - 1)
        close
    } else {
        use count(n - 1)
        close
    }",
    );
    let license = span(&src, "close n - 1 < n and\n        0 <= n");
    for ((start, _), arm) in src.match_indices(CALL).zip(["if", "else"]) {
        let scope = at(&src, start + CALL.len());
        assert_eq!(scope["path"], json!([arm]));
        let [use_fact] = uses(&scope).try_into().unwrap();
        assert_eq!(use_fact["licensed_by"], license);
    }
}

#[test]
fn an_arm_local_license_stays_in_that_arm() {
    let claim = "close 0 <= n and n - 1 < n";
    let src = EXAMPLE.replace(CLAIMS, "").replace(
        DIRECT_END,
        &format!(
            "    if P(n) {{
        {claim}
        {CALL}
        close
    }} else {{
        {CALL}
        close
    }}"
        ),
    );
    let first = at(&src, src.find(CALL).unwrap() + CALL.len());
    assert_eq!(first["path"], json!(["if"]));
    let [use_fact] = uses(&first).try_into().unwrap();
    assert_eq!(use_fact["licensed_by"], span(&src, claim));
    let second = at(&src, src.rfind(CALL).unwrap() + CALL.len());
    assert_eq!(second["path"], json!(["else"]));
    assert!(uses(&second).is_empty(), "{second}");
    assert_eq!(second["goals"][0]["kind"], "decrease");
}

#[test]
fn a_structural_use_has_no_licensing_statement() {
    let src = "data Nat = Zero | Succ(Nat)
spec visit(t: Nat) { t = t }
proof visit {
    decreases t
    match t {
        Zero { close }
        Succ(k) {
            use visit(k)
            close
        }
    }
}";
    let call = "use visit(k)";
    let scope = at(src, src.find(call).unwrap() + call.len());
    let [use_fact] = uses(&scope).try_into().unwrap();
    assert_eq!(use_fact["licensed_by"], Value::Null);
    assert!(scope["error"].is_null(), "{scope}");
}
