use super::super::{render, typed_events};
use serde_json::{Value, json};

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
