use super::*;
use crate::parser;
use caffeine_kernel::{check, close_cases};

const PARITY: &str = "spec demo(x: Int) {
    h: 2*x = 1
    show false
}
proof demo {
    close
}";

fn term(name: &str, op: u32, sort: &str, args: Vec<Value>) -> Value {
    json!(["app", name, op, sort, args])
}

fn int(n: &str) -> Value {
    term(n, 512, "Int", vec![])
}

fn event() -> Value {
    let x = term("x", 49167, "Int", vec![]);
    let lhs = term("*", 521, "Int", vec![int("2"), x]);
    let before = term("=", 258, "Bool", vec![lhs, int("1")]);
    let after = term("false", 257, "Bool", vec![]);
    json!({"kind":"rewrite","terms":[before,after],"assertion":0})
}

fn proposed(source: &str, parsed: &Value, data: &[Value]) -> Option<(Vec<String>, Option<usize>)> {
    let doc = parser::parse(source).unwrap();
    let goal = close_cases(&doc.decls, "demo").unwrap().remove(0).goal;
    let origins = crate::session::query::lower(&doc, &goal, 2000)
        .unwrap()
        .origins;
    let events: Vec<_> = data.iter().map(|d| format!("arithmetic {d}")).collect();
    suggest(
        &goal,
        &events,
        &origins,
        Some(&parsed.to_string()),
        |lines| {
            let candidate = parser::insert(source, &doc.slots[0], lines);
            let proposed = parser::parse(&candidate).unwrap();
            check(&proposed.decls, None).is_ok()
        },
    )
}

fn parsed(event: &Value) -> Value {
    let end = term("not", 265, "Bool", vec![term("false", 257, "Bool", vec![])]);
    json!([event["terms"][0], end, {"datatypes":[]}])
}

#[test]
fn parity_replays_both_orientations_with_the_original_index() {
    let good = event();
    let mut broken = good.clone();
    broken["assertion"] = json!(1);
    let mut data = vec![json!({"kind":"linear_conflict"}); 16];
    data.extend(vec![json!({"kind":"integer_cut"}); 16]);
    data.extend([broken, good.clone()]);
    let (lines, index) = proposed(PARITY, &parsed(&good), &data).unwrap();
    assert_eq!(index, Some(33));
    assert_eq!(lines.len(), 3);
    assert!(lines[0].ends_with("x >= 1 by round h 2"));
    assert!(lines[1].ends_with("-1 * x >= 0 by round h 2"));
    assert!(lines[2].ends_with("false by lin 1 working1, 1 working2"));
}

#[test]
fn missing_ambiguous_or_mismatched_roots_never_receive_credit() {
    let good = event();
    let mut candidates = vec![good.clone(); 7];
    candidates[0]["assertion"] = Value::Null;
    candidates[1]["assertion"] = json!(1);
    candidates[2]["terms"][1] = term("true", 256, "Bool", vec![]);
    candidates[3]["terms"][1][3] = json!("Int");
    candidates[4]["terms"][0][4][0][3] = json!("Real");
    candidates[5]["terms"][0][4][1] = int("3");
    candidates[6]["terms"]
        .as_array_mut()
        .unwrap()
        .push(int("1"));
    for data in candidates {
        assert_eq!(proposed(PARITY, &parsed(&good), &[data]).unwrap().1, None);
    }
    let before = &good["terms"][0];
    for inputs in [json!([before, before]), json!([before]), json!([])] {
        assert_eq!(
            proposed(PARITY, &inputs, std::slice::from_ref(&good))
                .unwrap()
                .1,
            None
        );
    }
}

#[test]
fn a_false_claim_about_an_exact_division_stays_open() {
    let mut fake = event();
    fake["terms"][0][4][1] = int("2");
    assert!(proposed(&PARITY.replace("= 1", "= 2"), &parsed(&fake), &[fake]).is_none());
}

#[test]
fn sign_reversing_bound_has_to_match_the_observed_result() {
    let source = PARITY
        .replace("2*x = 1", "-2*x >= -3")
        .replace("show false", "show x <= 1");
    let x = term("x", 49167, "Int", vec![]);
    let lhs = term("*", 521, "Int", vec![int("-2"), x.clone()]);
    let before = term(">=", 515, "Bool", vec![lhs, int("-3")]);
    let after = term("<=", 514, "Bool", vec![x, int("1")]);
    let mut data = json!({"kind":"rewrite","terms":[before,after],"assertion":0});
    let inputs = parsed(&data);
    let (lines, origin) = proposed(&source, &inputs, std::slice::from_ref(&data)).unwrap();
    assert_eq!(origin, Some(0));
    assert_eq!(lines, ["arith working1: (x <= 1) by round h 2"]);
    data["terms"][1][4][1] = int("2");
    assert_eq!(proposed(&source, &inputs, &[data]).unwrap().1, None);
}

#[test]
fn a_rejected_edit_can_never_claim_its_event() {
    let doc = parser::parse(PARITY).unwrap();
    let goal = close_cases(&doc.decls, "demo").unwrap().remove(0).goal;
    let origins = crate::session::query::lower(&doc, &goal, 2000)
        .unwrap()
        .origins;
    let trace = vec![format!("arithmetic {}", event()); 2];
    let capture = parsed(&event()).to_string();
    let mut attempts = 0;
    let (_, index) = suggest(&goal, &trace, &origins, Some(&capture), |_| {
        attempts += 1;
        attempts == 2
    })
    .unwrap();
    assert_eq!(index, Some(1));
    assert!(suggest(&goal, &trace, &origins, Some(&capture), |_| false).is_none());
}

#[test]
fn an_intermediate_rounded_bound_must_contribute_to_the_contradiction() {
    let source = PARITY
        .replace("2*x = 1", "2*x >= 3")
        .replace("show false", "show x+x >= 4");
    let x = term("x", 49167, "Int", vec![]);
    let lhs = term("*", 521, "Int", vec![int("2"), x.clone()]);
    let before = term(">=", 515, "Bool", vec![lhs, int("3")]);
    let after = term(">=", 515, "Bool", vec![x.clone(), int("2")]);
    let data = json!({"kind":"rewrite","terms":[before,after],"assertion":0});
    let sum = term("+", 518, "Int", vec![x.clone(), x]);
    let goal = term(">=", 515, "Bool", vec![sum, int("4")]);
    let inputs = json!([before, term("not", 265, "Bool", vec![goal])]);
    let (lines, index) = proposed(&source, &inputs, &[data]).unwrap();
    assert_eq!(index, Some(0));
    assert_eq!(lines.len(), 2);
    assert!(lines[0].ends_with("x >= 2 by round h 2"));
    assert!(lines[1].ends_with("false by lin 1 @goal, 2 working1"));
}
