use super::*;
use crate::{parser, session::hints::from_query, trace::Trace};
use caffeine_kernel::close_cases;
use serde_json::json;

const EXAMPLE: &str = include_str!("../../../../../examples/polymorphic.caf");

fn events(formal: &str, actual: &Value, arg: Value) -> [String; 3] {
    let variable = json!({"var": formal});
    let formula = |sort: &Value, trigger: bool| {
        let term = json!(["var", 0, sort]);
        let applied = json!(["app", "f", 49167, sort, [term]]);
        let patterns = if trigger {
            json!([[applied]])
        } else {
            json!([])
        };
        json!([["forall", [["x", sort]], ["app", "=", 258, "Bool", [applied, term]], {
            "qid": "id", "skid": null, "weight": 1, "patterns": patterns, "no_patterns": []
        }]])
    };
    let original = formula(&variable, false);
    let instance = formula(actual, true);
    [
        format!(
            "specialize {}",
            json!({"substitution": [[variable, actual]], "original": original, "instance": instance})
        ),
        "batch (complete 0 0 0 0)".into(),
        format!(
            "requested {}",
            json!({"quantifier": instance, "arguments": [arg]})
        ),
    ]
}

fn solve(source: &str, target: &str, events: impl FnOnce(&Query) -> Vec<String>) -> Search {
    let doc = parser::parse(source).unwrap();
    let slot = doc
        .slots
        .iter()
        .find(|slot| slot.theorem == target)
        .unwrap();
    let goal = close_cases(&doc.decls, target).unwrap().remove(0).goal;
    let q = crate::session::query::lower(&doc, &goal, 1000).unwrap();
    from_query(
        source,
        &doc,
        slot,
        &goal,
        &events(&q),
        &q,
        &Trace::default(),
    )
}

fn integer(request: impl FnOnce([String; 3]) -> Vec<String>) -> Search {
    let source = EXAMPLE.replace("    use id[Int](n)\n", "");
    solve(&source, "integer", |q| {
        let actual = json!("Int");
        request(events(
            &q.sort_offers["id"][0],
            &actual,
            json!(["app", "n", 49167, actual, []]),
        ))
    })
}

#[test]
fn paired_events_replay_an_explicit_sort_use() {
    let search = integer(Vec::from);
    assert_eq!(search.proposal.unwrap().lines, ["use id[Int](n)"]);
    assert_eq!(search.unused_allows.unwrap(), []);
    assert!(search.untranslatable_events.is_empty());
}

#[test]
fn a_supported_trace_does_not_close_an_unproved_goal() {
    let source = EXAMPLE
        .replace("    use id[Int](n)\n", "")
        .replace("{ f[Int, Int](n) = n }", "{ f[Int, Int](n) = 0 }");
    let search = solve(&source, "integer", |q| {
        events(
            &q.sort_offers["id"][0],
            &json!("Int"),
            json!(["app", "n", 49167, "Int", []]),
        )
        .into()
    });
    assert!(search.proposal.is_none());
    assert_eq!(
        search
            .unused_events
            .iter()
            .map(|event| event.index)
            .collect::<Vec<_>>(),
        [0, 2]
    );
}

#[test]
fn missing_or_duplicate_specializations_do_not_supply_a_use() {
    let requests = [
        (
            integer(|[_, _, request]| vec![request]),
            "missing_specialization",
        ),
        (
            integer(|[spec, _, request]| vec![request, spec]),
            "missing_specialization",
        ),
        (
            integer(|[spec, _, request]| vec![spec.clone(), spec, request]),
            "ambiguous_specialization",
        ),
        (
            integer(|[spec, _, request]| vec![spec.clone(), request, spec]),
            "ambiguous_specialization",
        ),
        (
            integer(|[spec, _, _]| vec![spec]),
            "specialization_without_supported_request",
        ),
    ];
    for (search, reason) in requests {
        assert!(search.proposal.is_none());
        assert!(
            search
                .untranslatable_events
                .iter()
                .any(|event| event.reason == reason)
        );
    }
}

#[test]
fn typed_budget_fails_closed_without_using_a_trace_prefix() {
    let search = integer(|[spec, _, request]| {
        std::iter::once(spec)
            .chain(std::iter::repeat_n(request, MAX_EVENTS))
            .collect()
    });
    assert!(search.proposal.is_none());
    assert_eq!(search.untranslatable_events.len(), MAX_EVENTS + 1);
    assert!(
        search
            .untranslatable_events
            .iter()
            .all(|event| event.reason == "typed_event_limit")
    );
}

#[test]
fn changed_quantified_body_and_unfamiliar_arguments_stay_open() {
    for (search, reason) in [
        (
            integer(|[spec, _, request]| vec![spec, request.replace("\"f\"", "\"different\"")]),
            "missing_specialization",
        ),
        (
            integer(|[spec, _, request]| vec![spec, request.replace("\"n\"", "\"x!0\"")]),
            "untranslatable_arguments",
        ),
        (
            integer(|[spec, _, request]| {
                vec![
                    spec,
                    request.replace("49167,\"Int\",[]", "49167,\"Bool\",[]"),
                ]
            }),
            "untranslatable_arguments",
        ),
        (
            integer(|[spec, _, request]| {
                let mut body: Value =
                    serde_json::from_str(spec.split_once(' ').unwrap().1).unwrap();
                body["substitution"][0][1] = json!("Bool");
                vec![format!("specialize {body}"), request]
            }),
            "specialization_shape_changed",
        ),
    ] {
        assert!(search.proposal.is_none());
        assert!(
            search
                .untranslatable_events
                .iter()
                .any(|event| event.reason == reason)
        );
    }
}

#[test]
fn one_specialization_can_support_a_retained_and_a_redundant_request() {
    let search = integer(|[spec, batch, request]| vec![spec, batch, request.clone(), request]);
    assert_eq!(search.proposal.unwrap().lines, ["use id[Int](n)"]);
    assert_eq!(
        search.unused_events,
        [super::super::EventDrop {
            index: 3,
            reason: "duplicate"
        }]
    );
    assert!(search.untranslatable_events.is_empty());
}

#[test]
fn a_rigid_sort_is_rendered_using_the_enclosing_spec_parameter() {
    let source = "function f[A, B](A) -> B
spec id[A](x: A) { f[A, A](x) = x }
postulate id
spec rho[T](n: T) { f[T, T](n) = n }
proof rho {
    allow id
    close
}";
    let search = solve(source, "rho", |q| {
        let actual = json!(&q.rigids["T"]);
        events(
            &q.sort_offers["id"][0],
            &actual,
            json!(["app", "n", 49167, actual, []]),
        )
        .into()
    });
    assert_eq!(search.proposal.unwrap().lines, ["use id[T](n)"]);
}

#[test]
fn typed_numerals_can_exceed_machine_precision() {
    let numeral = "-123456789012345678901234567890";
    let source = EXAMPLE.replace("    use id[Int](n)\n", "").replace(
        "spec integer(n: Int) { f[Int, Int](n) = n }",
        &format!("spec integer {{ f[Int, Int]({numeral}) = {numeral} }}"),
    );
    let search = solve(&source, "integer", |q| {
        events(
            &q.sort_offers["id"][0],
            &json!("Int"),
            json!(["app", numeral, 512, "Int", []]),
        )
        .into()
    });
    assert_eq!(
        search.proposal.unwrap().lines,
        [format!("use id[Int]({numeral})")]
    );
}

#[test]
fn resolves_triangular_substitution_in_formal_order_and_rejects_cycles() {
    let formals = ["a".into(), "b".into()];
    let pairs = json!([[{"var": "b"}, "Int"], [{"var": "a"}, {"var": "b"}]]);
    let subst = Substitution::read(&pairs, &formals).unwrap();
    assert_eq!(subst.actual(&formals[0]), Some(&json!("Int")));
    assert_eq!(subst.actual(&formals[1]), Some(&json!("Int")));
    let cycle = json!([[{"var": "a"}, {"var": "b"}], [{"var": "b"}, {"var": "a"}]]);
    assert_eq!(
        Substitution::read(&cycle, &formals).unwrap().actual("a"),
        None
    );
    let duplicates = json!([[{"var": "a"}, "Int"], [{"var": "a"}, "Int"]]);
    assert!(Substitution::read(&duplicates, &formals).is_none());
}

#[test]
fn worker_cutoff_cannot_certify_a_unique_specialization() {
    let search = integer(|records| {
        let mut trace = records.to_vec();
        trace.push("truncated (observation_limit)".into());
        trace
    });
    assert!(search.proposal.is_none());
    assert!(
        search
            .untranslatable_events
            .iter()
            .any(|e| e.reason == "typed_event_limit")
    );
}

#[test]
fn datatype_footer_is_not_a_term_argument() {
    let source = format!(
        "data Color = Blue | Red\n{}",
        EXAMPLE
            .replace("    use id[Int](n)\n", "")
            .replace("n: Int", "n: Color")
            .replace("f[Int, Int]", "f[Color, Color]")
    );
    let search = solve(&source, "integer", |q| {
        let actual = json!({"datatype": "Color"});
        let [spec, batch, request] = events(
            &q.sort_offers["id"][0],
            &actual,
            json!(["app", "n", 49167, actual, []]),
        );
        let mut capture: Value =
            serde_json::from_str(request.strip_prefix("requested ").unwrap()).unwrap();
        capture["arguments"]
            .as_array_mut()
            .unwrap()
            .push(json!({"datatypes": []}));
        vec![spec, batch, format!("requested {capture}")]
    });
    assert_eq!(search.proposal.unwrap().lines, ["use id[Color](n)"]);
}

#[test]
fn colliding_typed_user_names_require_the_native_alias() {
    for name in ["div", "mod"] {
        let source = EXAMPLE.replace("    use id[Int](n)\n", "").replace(
            "spec integer(n: Int) { f[Int, Int](n) = n }",
            &format!("spec integer({name}: Int) {{ f[Int, Int]({name}) = {name} }}"),
        );
        let search = |native: &str| {
            solve(&source, "integer", |q| {
                events(
                    &q.sort_offers["id"][0],
                    &json!("Int"),
                    json!(["app", native, 49167, "Int", []]),
                )
                .into()
            })
        };
        let good = search(&format!("$caffeine.user.{name}"));
        assert_eq!(
            good.proposal.unwrap().lines,
            [format!("use id[Int]({name})")]
        );
        let bad = search(name);
        assert!(bad.proposal.is_none());
        assert!(
            bad.untranslatable_events
                .iter()
                .any(|e| e.reason == "untranslatable_arguments")
        );
    }
}
