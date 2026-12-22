use super::*;

const TWICE: &str = include_str!("../../../examples/twice.open.caf");

#[test]
fn untrusted_success_never_replaces_a_missing_instance() {
    let doc = parse(TWICE).unwrap();
    let goal = close_cases(&doc.decls, "twice").unwrap().remove(0).goal;
    let propose = |events: &[&str]| {
        hints::propose(
            TWICE,
            &doc,
            &doc.slots[0],
            &goal,
            &events.iter().map(|s| s.to_string()).collect::<Vec<_>>(),
            &hints::Order::default(),
            &query::lower(&doc, &goal, 1000).unwrap().allowed,
        )
        .proposal
    };
    for events in [
        ["unsat", "requested (step a)"],
        ["requested (step a)", "requested (step (f a))\nclose"],
        ["requested (step a)", "requested (step |f(a)|)"],
        ["requested (step a)", "satisfied (step (f a))"],
    ] {
        assert_eq!(propose(&events), None);
    }
    let valid = propose(&[
        "requested (step a)",
        "requested (step (f a))",
        "requested (step (f (f a)))",
    ])
    .unwrap();
    assert_eq!(valid.lines, ["use step(a)", "use step(f(a))"]);
    let inserted = parser::insert(TWICE, &doc.slots[0], &valid.lines);
    assert_eq!(inserted, include_str!("../../../examples/twice.caf"));
    assert_eq!(run(&inserted, false).unwrap()["checked"], true);
    assert_eq!(run(TWICE, false).unwrap()["checked"], false);
}

#[test]
fn induction_substitutes_inside_pattern_groups() {
    let src = "sort A
data T = Leaf | Node(T)
predicate P(A, T)
spec every(e: T, a: A) {
    spec h(x: A) {
        P(x, e)
        trigger P(x, e)
    }
    show P(a, e)
}
proof every {
    induction e {
        Leaf { close }
        Node(c) with ih { close }
    }
}";
    for src in [
        src.to_owned(),
        src.replace("induction e", "cases e")
            .replace(" with ih", ""),
        src.replace("induction e", "decreases e\n    cases e")
            .replace(" with ih", ""),
    ] {
        let report = run(&src, false).unwrap();
        for (i, term) in ["Leaf", "(Node c)"].iter().enumerate() {
            let script = report["cases"][i]["smt"].as_str().unwrap();
            assert!(
                script.contains(&format!(":pattern ((P x {term})) :qid h")),
                "{script}"
            );
        }
    }
}

#[test]
fn missing_close_needs_an_edit_even_on_reflexivity() {
    let src = "sort A\nspec t(x: A) { x = x }\nproof t {\n}";
    let out = run(src, true).unwrap();
    assert_eq!(out["checked"], false);
    assert_eq!(out["cases"][0]["solver"], "");
    let accepted = out["proposal"].as_str().unwrap();
    assert_eq!(run(accepted, false).unwrap()["checked"], true);
}

#[test]
fn multibinder_substitutions_follow_binder_order_not_callback_order() {
    let src = "sort A
sort B
predicate P(A, B)
spec no(x: A, y: B) {
    not P(x, y)
    trigger P(x, y)
}
postulate no
spec pair() {
    pairFact: exists x: A, y: B. P(x, y)
    show false
}
proof pair {
    allow no
    close
}";
    let doc = parse(src).unwrap();
    let goal = close_cases(&doc.decls, "pair").unwrap().remove(0).goal;
    let q = query::lower(&doc, &goal, 1000).unwrap();
    let events = [
        "skolem (pairFact y y!0)",
        "skolem (pairFact x x!1)",
        "requested (no x!1 y!0)",
    ]
    .map(String::from);
    let lines = hints::propose(
        src,
        &doc,
        &doc.slots[0],
        &goal,
        &events,
        &q.order,
        &q.allowed,
    )
    .proposal
    .unwrap();
    assert_eq!(
        lines.aliases,
        ["x!1 ↦ xa · proposed witness", "y!0 ↦ xb · proposed witness"]
    );
    assert_eq!(lines.lines, ["use pairFact with xa, xb", "use no(xa, xb)"]);
    let src = src.replace(
        "pairFact: exists x: A, y: B. P(x, y)",
        "constant a: A\n    constant b: B\n    P(a, b)",
    );
    let doc = parse(&src).unwrap();
    let goal = close_cases(&doc.decls, "pair").unwrap().remove(0).goal;
    let events = ["der (no y b)", "der (no x a)"].map(String::from);
    let lines = hints::propose(
        &src,
        &doc,
        &doc.slots[0],
        &goal,
        &events,
        &q.order,
        &q.allowed,
    )
    .proposal
    .unwrap();
    assert_eq!(lines.lines, ["use no(a, b)"]);
}

#[test]
fn nested_definitions_do_not_shift_the_next_source_binder() {
    let src = "sort A
predicate P(A)
predicate Q(A)
def inner(a: A) -> Bool {
    inner(a) = exists x: A. P(x)
}
def someP(a: A) -> Bool {
    someP(a) = inner(a)
}
spec t(a: A) {
    h: someP(a) implies forall y: A. Q(y)
    show false
}
proof t {
    close
}";
    let page = run(src, false).unwrap();
    let script = page["cases"][0]["smt"].as_str().unwrap();
    assert!(
        !script.contains("(P x)") && script.contains("(someP a)") && script.contains("(Q y)"),
        "{script}"
    );
}

#[test]
fn solver_names_cannot_shift_past_a_quantified_argument() {
    for (def, call) in [
        ("def some() -> Bool { some() = exists x: A. P(x) }", "some"),
        (
            "def id(b: Bool) -> Bool { id(b) = b }",
            "id(exists x: A. P(x))",
        ),
    ] {
        let src = format!(
            "sort A\npredicate P(A)\npredicate Q(A)\n{def}\nspec t() {{\n    h: {call} implies forall y: A. Q(y)\n    show false\n}}\nproof t {{ close }}"
        );
        let page = run(&src, false).unwrap();
        let script = page["cases"][0]["smt"].as_str().unwrap();
        assert!(
            !script.contains("(P y)")
                && script.contains("(Q y)")
                && script.contains("(P ") == call.starts_with("id"),
            "{script}"
        );
    }
}

#[test]
fn a_shared_solver_name_does_not_identify_two_witnesses() {
    let src = "sort A
predicate P(A)
spec no(y: A) { not P(y) }
postulate no
spec demo() {
    fact: exists x: A, y: A. P(y)
    show false
}
proof demo {
    allow no
    close
}";
    let doc = parse(src).unwrap();
    let goal = close_cases(&doc.decls, "demo").unwrap().remove(0).goal;
    let q = query::lower(&doc, &goal, 1000).unwrap();
    let propose = |first: &str| {
        let events = [
            format!("skolem (fact x {first})"),
            "skolem (fact y w)".into(),
            "requested (no w)".into(),
        ];
        hints::propose(
            src,
            &doc,
            &doc.slots[0],
            &goal,
            &events,
            &q.order,
            &q.allowed,
        )
        .proposal
    };
    assert!(propose("w").is_none());
    assert!(propose("other").is_some());
}

fn observed(events: &[&str]) -> Observation {
    Observation {
        output: "unsat\n".into(),
        assertions: vec!["[]".into(); 3],
        events: events.iter().map(|event| (*event).into()).collect(),
        ..Observation::default()
    }
}

#[test]
fn injected_solver_processes_each_open_case_and_rechecks_one_proposal() {
    let source = "sort A
data T = Leaf | Node(T)
predicate P(T)
spec all(x: T) { P(x) }
postulate all
spec demo(e: T) { P(e) }
proof demo {
    allow all
    induction e {
        Leaf { close }
        Node(c) with ih { close }
    }
}";
    let mut requests = Vec::new();
    let report = run_with_solver(source, true, |query| {
        let event = if requests.is_empty() {
            "requested (all Leaf)"
        } else {
            "requested (all (Node c))"
        };
        requests.push(query);
        Ok(observed(&[event]))
    })
    .unwrap();
    assert_eq!(requests.len(), 2);
    assert_eq!(report["checked"], false);
    assert_eq!(report["cases"][1]["name"], "Node");
    assert_eq!(report["cases"][1]["checked"], false);
    let accepted = report["proposal"].as_str().unwrap();
    assert!(accepted.contains("allow all"));
    let rechecked = run_with_solver(accepted, true, |_| panic!("checked cases need no solver"));
    assert_eq!(rechecked.unwrap()["checked"], true);
}

#[test]
fn injected_solver_status_or_failure_cannot_authorize_an_edit() {
    let untouched = run_with_solver(TWICE, false, |_| panic!("inspection needs no solver"));
    assert_eq!(untouched.unwrap()["checked"], false);

    let status_only = run_with_solver(TWICE, true, |_| Ok(observed(&[]))).unwrap();
    assert_eq!(
        status_only["cases"][0]["solver"],
        "Z3 thinks the goal follows"
    );
    assert_eq!(status_only["checked"], false);
    assert!(status_only["proposal"].is_null());

    let failure = run_with_solver(TWICE, true, |_| Err("callback failed".into())).unwrap();
    assert_eq!(failure["cases"][0]["notes"], json!(["callback failed"]));
    assert!(failure["proposal"].is_null());
}

#[test]
fn injected_solver_reopens_snapshot_without_proof_edits() {
    let source = "spec {\n    true\n    show false\n}\n";
    let report = run_with_solver(source, true, |query| {
        assert!(query.contains("(assert true)\n"));
        assert!(!query.contains("(not false)"));
        Ok(observed(&[]))
    })
    .unwrap();
    assert_eq!(report["cases"][0]["solver"], "Z3 thinks the goal follows");
    assert!(report["proposal"].is_null());
    assert!(
        report["cases"][0]["notes"][0]
            .as_str()
            .unwrap()
            .contains("original source")
    );
}

#[test]
fn a_later_spec_can_guide_search_without_becoming_an_assumption() {
    let src = "sort A
predicate P(A)
spec seed(x: A) { P(x) }
postulate seed
spec first(x: A) { P(x) }
proof first {
    allow later
    close
}
spec later(y: A) { P(y) }
proof later {
    use seed(y)
    close
}";
    let report = run_with_solver(src, true, |query| {
        assert!(query.contains(":qid later") && !query.contains("seed"));
        Ok(observed(&["requested (later x)"]))
    })
    .unwrap();
    assert_eq!(report["checked"], false);
    let proposal = report["proposal"].as_str().unwrap();
    assert!(proposal.contains("use later(x)"));
    assert!(check(&parse(proposal).unwrap().decls, None).is_ok());
}

#[test]
fn local_fact_is_not_a_recursive_use_of_a_spec_with_the_same_name() {
    let src = "spec t() {\n    t: false\n    show false\n}\nproof t {\n    use t\n    close\n}";
    assert!(check(&parse(src).unwrap().decls, None).is_ok());
}
