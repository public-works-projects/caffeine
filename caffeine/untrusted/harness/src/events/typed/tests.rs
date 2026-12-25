use super::super::{render, typed_events};
use serde_json::{Value, json};

mod real;
mod word;

fn event(kind: &str, data: Value) -> String {
    format!("{kind} {data}")
}

fn rule(sort: &Value) -> Value {
    json!([
        ["forall", [["x", "K"]],
            ["app", "p", 49167, "Bool", [["var", 0, "K"], ["app", "seed", 49167, sort, []]]],
            {"qid": "rule"}],
        {"datatypes": [], "schemes": [["seed", [], {"var": "A"}]]}
    ])
}

#[test]
fn keep_typed_payloads_at_their_raw_indices() {
    let data = json!({"quantifier": rule(&json!("U")), "arguments": []});
    let events = [
        "der (h x v)".into(),
        event("requested", data.clone()),
        "der {broken".into(),
        event("future", json!({"unknown": ["kept"]})),
    ];
    assert_eq!(
        typed_events(&events),
        [
            json!({"index": 1, "kind": "requested", "data": data}),
            json!({"index": 3, "kind": "future", "data": {"unknown": ["kept"]}})
        ]
    );
    let (kinds, descriptions) = render(&events);
    assert_eq!(
        kinds,
        [Some("der"), Some("requested"), None, Some("future")]
    );
    assert_eq!(descriptions.len(), events.len());
    assert!(descriptions[3].starts_with("Event unavailable"));
}

#[test]
fn distinguish_homonymous_rules_by_rank_with_equal_binders_and_arguments() {
    let request = |sort| {
        event(
            "requested",
            json!({
                "quantifier": rule(&json!(sort)),
                "arguments": [["app", "k", 49167, "K", []]]
            }),
        )
    };
    let (_, descriptions) = render(&[request("V"), request("U")]);
    assert_eq!(
        descriptions,
        [
            "Requested · rule(x: K) · ranks p(K, V) → Bool · arguments (k: K)",
            "Requested · rule(x: K) · ranks p(K, U) → Bool · arguments (k: K)"
        ]
    );
}

#[test]
fn describe_datatype_and_sort_applications_on_both_sides_of_specialization() {
    let variable = json!({"var": "A"});
    let instantiated = json!({"datatype": "Lst", "args": ["Int"]});
    let actual = json!({"sort": "Box", "args": [instantiated]});
    let events = [event(
        "specialize",
        json!({
            "substitution": [[variable, actual]],
            "original": rule(&variable),
            "instance": rule(&actual)
        }),
    )];
    let (_, descriptions) = render(&events);
    assert_eq!(
        descriptions[0],
        "Sort specialization · 'A ↦ Box[Lst[Int]] · original rule(x: K) · ranks p(K, 'A) → Bool · instance rule(x: K) · ranks p(K, Box[Lst[Int]]) → Bool"
    );
}

#[test]
fn specialization_can_observe_a_ground_formula_with_a_schematic_rank() {
    let events = [event(
        "specialize",
        json!({
            "substitution": [[{"var": "A"}, "U"]],
            "original": [["app", "p", 49167, "Bool", [["app", "seed", 49167, {"var": "A"}, []]]]],
            "instance": [["app", "p", 49167, "Bool", [["app", "seed", 49167, "U", []]]]]
        }),
    )];
    let (_, descriptions) = render(&events);
    assert_eq!(
        descriptions[0],
        "Sort specialization · 'A ↦ U · original p(seed: 'A): Bool · instance p(seed: U): Bool"
    );
}

#[test]
fn keep_pre_specialization_sorts_and_skolem_arguments() {
    let quantifier = json!([["exists", [["x", {"var": "A"}], ["z", "A"]],
        ["app", "p", 49167, "Bool", [["var", 1, {"var": "A"}]]],
        {"qid": {"int": 4}}
    ]]);
    let der = |index| {
        event(
            "der",
            json!({
                "quantifier": quantifier,
                "binder": index,
                "term": [["app", "seed", 49167, {"var": "A"}, []]]
            }),
        )
    };
    let skolem = event(
        "skolem",
        json!({
            "quantifier": quantifier,
            "binder": 0,
            "term": [["app", "x!0", 49167, {"var": "A"}, [["var", 0, "K"]]]]
        }),
    );
    let events = [der(0), skolem, der(2)];
    let (kinds, descriptions) = render(&events);
    assert_eq!(kinds, [Some("der"), Some("skolem"), Some("der")]);
    assert_eq!(
        descriptions[0],
        "Equality elimination · #4(x: 'A, z: A) · ranks p('A) → Bool · x: 'A ↦ seed: 'A"
    );
    assert!(descriptions[1].ends_with("x: 'A ↦ x!0(var[0]: K): 'A"));
    assert!(descriptions[2].starts_with("Event unavailable"));
}

fn inference() -> Value {
    let local = json!(["app", "x", 49167, "Int", []]);
    let int = |value: &str| json!(["app", value, 512, "Int", []]);
    let product = json!(["app", "*", 521, "Int", [int("2"), local]]);
    json!({
        "kind": "derived_bound",
        "terms": [
            ["app", ">=", 515, "Bool", [product, int("3")]],
            ["app", ">=", 515, "Bool", [local, int("2")]],
            {"datatypes": []}
        ],
        "rows": [{"atom": 0, "negated": false, "coefficient": "1/2"}],
        "conclusion": {"atom": 1, "negated": false}
    })
}

#[test]
fn distinguishes_weighted_bounds_from_unweighted_cut_support_and_conflicts() {
    let weighted = inference();
    let mut cut = weighted.clone();
    cut["kind"] = json!("integer_cut");
    cut["rows"][0]
        .as_object_mut()
        .unwrap()
        .remove("coefficient");
    cut["conclusion"]["negated"] = json!(true);
    let mut conflict = weighted.clone();
    conflict["kind"] = json!("linear_conflict");
    conflict.as_object_mut().unwrap().remove("conclusion");
    let (_, descriptions) = render(&[
        event("arithmetic", weighted),
        event("arithmetic", cut),
        event("arithmetic", conflict),
    ]);
    assert_eq!(
        descriptions,
        [
            "Derived bound · conclusion (x >= 2) · candidate weighted rows · 1/2 × (((2 * x) >= 3))",
            "Integer cut · conclusion not (x >= 2) · support · ((2 * x) >= 3)",
            "Linear conflict · 1/2 × (((2 * x) >= 3))"
        ]
    );
}

#[test]
fn missing_or_out_of_range_conclusions_leave_the_raw_inference_available() {
    let mut missing = inference();
    missing.as_object_mut().unwrap().remove("conclusion");
    let mut no_polarity = inference();
    no_polarity["conclusion"]
        .as_object_mut()
        .unwrap()
        .remove("negated");
    let mut metadata_index = inference();
    metadata_index["conclusion"]["atom"] = json!(2);
    let mut out_of_range = inference();
    out_of_range["conclusion"]["atom"] = json!(100);
    let events =
        [missing, no_polarity, metadata_index, out_of_range].map(|data| event("arithmetic", data));
    let (kinds, descriptions) = render(&events);
    assert_eq!(kinds, [Some("arithmetic"); 4]);
    assert!(
        descriptions
            .iter()
            .all(|d| d.starts_with("Event unavailable"))
    );
    assert_eq!(typed_events(&events).len(), events.len());
}

#[test]
fn arithmetic_fields_preserve_the_tree_but_order_numeric_sums() {
    let x = json!(["app", "x", 49167, "Int", []]);
    let y = json!(["app", "y", 49167, "Int", []]);
    let one = json!(["app", "1", 512, "Int", []]);
    let sum = json!(["app", "+", 518, "Int", [y, x, x, one]]);
    let less = json!(["app", "<=", 514, "Bool", [sum, one]]);
    let mut data = inference();
    data["terms"] = json!([less, one, sum, x]);
    data["rows"] =
        json!([{"atom":0,"negated":true,"coefficient":"2"},{"lhs":2,"rhs":1,"coefficient":"-2"}]);
    data["conclusion"]["atom"] = json!(0);
    let raw = event("arithmetic", data.clone());
    let events = typed_events(&[raw]);
    let fields = &events[0]["data"];
    assert_eq!(fields["terms"], data["terms"]);
    assert_eq!(fields["conclusion"]["text"], "((x + x + y + 1) <= 1)");
    assert_eq!(fields["rows"][0]["text"], "not ((x + x + y + 1) <= 1)");
    assert_eq!(fields["rows"][1]["text"], "(x + x + y + 1) = 1");
    assert_eq!(fields["rows"][1]["coefficient"], "-2");
}

#[test]
fn never_offer_abbreviated_or_malformed_text_as_a_whole_row() {
    let mut data = inference();
    data["conclusion"]["atom"] = json!(9);
    let long = vec![json!(["app", "x", 49167, "Int", []]); 7];
    data["terms"][0][4][0] = json!(["app", "+", 518, "Int", long]);
    let events = typed_events(&[event("arithmetic", data)]);
    let fields = &events[0]["data"];
    assert!(fields["conclusion"]["text"].is_null());
    assert!(fields["rows"][0]["text"].is_null());
    assert_eq!(fields["terms"][0][4][0][4].as_array().unwrap().len(), 7);
}

#[test]
fn sum_order_uses_the_arguments_of_an_opaque_factor() {
    let product = |coefficient: &str, operand: &str| {
        json!([
            "app",
            "*",
            521,
            "Int",
            [
                [
                    "app",
                    "f",
                    49167,
                    "Int",
                    [["app", operand, 49167, "Int", []]]
                ],
                ["app", coefficient, 512, "Int", []]
            ]
        ])
    };
    let x = product("3", "x");
    let y = product("2", "y");
    let sum = |a: &Value, b: &Value| json!(["app", "+", 518, "Int", [a, b]]);
    let raw = event(
        "arithmetic",
        json!({"kind":"rewrite","terms":[sum(&y,&x),sum(&x,&y)]}),
    );
    let entries = typed_events(&[raw]);
    let data = &entries[0]["data"];
    assert_eq!(data["before_text"], "((3 * f(x)) + (2 * f(y)))");
    assert_eq!(data["before_text"], data["after_text"]);
}
