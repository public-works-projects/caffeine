use super::suggest;
use caffeine_kernel::{Obligation, syntax::Expr};
use serde_json::{Value, json};

mod decrease;
mod inference;
mod rewrite;

fn name(name: &str) -> Expr {
    Expr::Name(name.into())
}

fn number(n: i64) -> Expr {
    name(&format!("$int.{n}"))
}

fn app(op: &str, a: Expr, b: Expr) -> Expr {
    Expr::App(format!("$int.{op}"), vec![a, b])
}

fn obligation(hypotheses: Vec<(&str, Expr)>, goal: Expr) -> Obligation {
    Obligation {
        theorem: "test".into(),
        case: None,
        check: None,
        locals: ["x", "y", "z"].map(|n| (n.into(), "Int".into())).into(),
        globals: Default::default(),
        definitions: Default::default(),
        instances: Vec::new(),
        hypotheses: hypotheses.into_iter().map(|(n, e)| (n.into(), e)).collect(),
        goal,
        original: String::new(),
        signatures: Default::default(),
        reserved: ["working1".into()].into(),
    }
}

fn chain() -> Obligation {
    let mut goal = obligation(
        vec![("hx", app("ge", name("x"), app("add", name("y"), number(2))))],
        app("ge", name("x"), app("add", name("z"), number(4))),
    );
    goal.instances.push((
        caffeine_kernel::syntax::Pos { line: 9, column: 5 },
        "hy".into(),
        vec![app("ge", name("y"), app("add", name("z"), number(2)))],
    ));
    goal
}

fn traced_chain() -> Value {
    let id = |name: &str| json!(["app", name, 49167, "Int", []]);
    let int = |n: &str| json!(["app", n, 512, "Int", []]);
    let add = |lhs: Value, rhs: Value| json!(["app", "+", 518, "Int", [lhs, rhs]]);
    let mul = |lhs: Value, rhs: Value| json!(["app", "*", 521, "Int", [lhs, rhs]]);
    let ge = |lhs: Value, rhs: Value| json!(["app", ">=", 515, "Bool", [lhs, rhs]]);
    json!({
        "kind": "linear_conflict",
        "terms": [
            ge(id("x"), add(id("y"), int("2"))),
            ge(mul(int("2"), id("y")), add(mul(int("2"), id("z")), int("4"))),
            ge(id("x"), add(id("z"), int("4"))),
            {"datatypes": []}
        ],
        "rows": [
            {"coefficient":"1", "atom":0, "negated":false, "assertion":0},
            {"coefficient":"1/2", "atom":1, "negated":false},
            {"coefficient":"1", "atom":2, "negated":true, "assertion":2}
        ]
    })
}

fn origins() -> Vec<String> {
    ["Premise hx", "use hy at line 9", "Negated goal"]
        .map(str::to_owned)
        .into()
}

#[test]
fn observed_rows_bind_scaled_terms_and_preserve_the_raw_index() {
    let events = [
        "batch (complete 0 0 0 0)".into(),
        format!("arithmetic {}", traced_chain()),
    ];
    let proof = suggest(&chain(), &events, &origins(), None, |lines| {
        assert_eq!(lines, ["arith working2: false by lin 1 @1, 1 @goal, 1 hx"]);
        true
    })
    .unwrap();
    assert_eq!(proof.1, Some(1));
}

#[test]
fn wrong_origin_weight_or_rank_has_no_observed_provenance() {
    let origin = |data: &mut Value| data["rows"][0]["assertion"] = json!(2);
    let weight = |data: &mut Value| data["rows"][1]["coefficient"] = json!("-1/2");
    let rank = |data: &mut Value| data["terms"][1][4][0][3] = json!("Real");
    let name = |data: &mut Value| data["terms"][0][4][0][1] = json!("fresh!7");
    for alter in [origin, weight, rank, name] {
        let mut data = traced_chain();
        alter(&mut data);
        let events = [format!("arithmetic {data}")];
        let (_, from_event) = suggest(&chain(), &events, &origins(), None, |_| true).unwrap();
        assert_eq!(from_event, None);
    }
}

#[test]
fn candidate_rejection_by_replay_propagates() {
    let events = [format!("arithmetic {}", traced_chain())];
    let mut inspected = 0;
    assert!(
        suggest(&chain(), &events, &origins(), None, |_| {
            inspected += 1;
            false
        })
        .is_none()
    );
    assert!(inspected >= 2);
}

#[test]
fn source_identity_uses_integers_beyond_64_bits() {
    let huge = name("$int.1000000000000000000000000000000000000");
    let x = name("x");
    let lhs = app("add", huge.clone(), x.clone());
    let rhs = app("add", x, huge);
    let goal = obligation(vec![], Expr::Eq(Box::new(lhs), Box::new(rhs)));
    let (lines, index) = suggest(&goal, &[], &[], None, |_| true).unwrap();
    assert_eq!(index, None);
    assert!(lines[0].ends_with("by norm"));
    assert!(lines[0].contains("1000000000000000000000000000000000000"));
}

#[test]
fn source_rounding_handles_negative_lower_bounds_and_parity() {
    let equality = Expr::Eq(
        Box::new(app("mul", number(2), name("x"))),
        Box::new(number(-3)),
    );
    let parity = obligation(vec![("h", equality)], Expr::False);
    let (lines, index) = suggest(&parity, &[], &[], None, |_| true).unwrap();
    assert_eq!(index, None);
    assert_eq!(lines.len(), 2);
    assert!(
        lines[0].contains("x >= -1 by round h 2") || lines[0].contains("-1 * x >= 2 by round h 2")
    );
}

#[test]
fn source_search_proposes_only_needed_square_or_product_working() {
    let x = name("x");
    let square = obligation(
        vec![],
        app("ge", app("mul", x.clone(), x.clone()), number(0)),
    );
    let (lines, _) = suggest(&square, &[], &[], None, |_| true).unwrap();
    assert_eq!(lines.len(), 2);
    assert!(lines[0].ends_with("by square x"));
    let y = name("y");
    let target = app("ge", app("mul", x.clone(), y.clone()), number(6));
    let premises = vec![
        ("hx", app("ge", x, number(2))),
        ("hy", app("ge", y, number(3))),
    ];
    let product = obligation(premises, target);
    let (lines, _) = suggest(&product, &[], &[], None, |_| true).unwrap();
    assert_eq!(lines.len(), 2);
    assert!(lines[0].ends_with("by product hx hy"));
}

#[test]
fn source_search_leaves_a_counterexample_open() {
    let lower = app("ge", app("mul", number(2), name("x")), number(-2));
    let goal = obligation(vec![("h", lower)], app("ge", name("x"), number(0)));
    assert!(suggest(&goal, &[], &[], None, |_| panic!("unjustified candidate")).is_none());
}

fn replay_source(text: &str, events: &[String]) -> Option<(Vec<String>, Option<usize>)> {
    use crate::parser;
    use caffeine_kernel::{check, close_cases};
    let doc = parser::parse(text).unwrap();
    assert!(check(&doc.decls, None).is_err());
    let goal = close_cases(&doc.decls, "demo").unwrap().remove(0).goal;
    let origins = crate::session::query::lower(&doc, &goal, 2000)
        .unwrap()
        .origins;
    suggest(&goal, events, &origins, None, |lines| {
        let candidate = parser::insert(text, &doc.slots[0], lines);
        let proposed =
            parser::parse(&candidate).unwrap_or_else(|e| panic!("{}\n{candidate}", e.message));
        check(&proposed.decls, None).is_ok()
    })
}

#[test]
fn generated_working_replays_as_source_for_each_supported_rule_family() {
    for text in [
        "spec demo(x: Int) {\n    show x - 1 < x\n}\nproof demo {\n    close\n}",
        "spec demo(x: Int) {\n    h: 2 * x = -3\n    show false\n}\nproof demo {\n    close\n}",
        "spec demo(x: Int) {\n    show x * x >= 0\n}\nproof demo {\n    close\n}",
        "spec demo(x: Int, y: Int) {\n    hx: x >= 2\n    hy: y >= 3\n    show x * y >= 6\n}\nproof demo {\n    close\n}",
    ] {
        let (lines, index) = replay_source(text, &[]).unwrap_or_else(|| panic!("{text}"));
        assert_eq!(index, None);
        assert!(lines.iter().all(|line| line.starts_with("arith ")));
    }
}

#[test]
fn observed_working_replays_with_a_concrete_use_and_the_negated_goal() {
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
    let mut trace = traced_chain();
    trace["rows"][0]["assertion"] = json!(1);
    let events = [format!("arithmetic {trace}")];
    let (lines, index) = replay_source(text, &events).unwrap();
    assert_eq!(index, Some(0));
    assert!(lines[0].ends_with("1 @1, 1 @goal, 1 hx"));
}

#[test]
fn displayed_links_use_unique_normalized_rows_in_parsed_order() {
    let mut data = traced_chain();
    for row in data["rows"].as_array_mut().unwrap() {
        row.as_object_mut().unwrap().remove("assertion");
    }
    let event = json!({"kind":"arithmetic","index":3,"data":data});
    let terms = &data["terms"];
    let neg = json!(["app", "not", 265, "Bool", [terms[2]]]);
    let capture = json!([neg,terms[0],terms[1],terms[1],{"datatypes":[]}]);
    let link = |count| {
        let mut events = [event.clone()];
        super::link_assertions(&chain(), &capture.to_string(), count, &mut events);
        events[0]["data"]["rows"].clone()
    };
    let rows = link(4);
    assert_eq!(rows[0]["assertion"], 1);
    assert_eq!(rows[0]["binding"], "normalized");
    assert!(rows[1].get("assertion").is_none());
    assert_eq!(rows[2]["assertion"], 0);
    assert_eq!(link(3), data["rows"]);
}

#[test]
fn rejected_euclidean_edit_never_escapes_search() {
    let goal = obligation(
        vec![],
        app("lt", app("mod", name("x"), number(5)), number(5)),
    );
    let mut attempted = false;
    let proposal = suggest(&goal, &[], &[], None, |lines| {
        attempted |= lines.iter().any(|line| line.contains("by euclid upper"));
        false
    });
    assert!(attempted);
    assert!(proposal.is_none());
}
