use super::*;

mod equations;

const TWICE: &str = "sort A
function f(A) -> A
predicate P(A)
spec step(x: A) { P(x) implies P(f(x)) }
postulate step
spec spare(x: A) { P(x) }
postulate spare
spec demo(a: A) {
    h: P(a)
    show P(f(f(a)))
}
proof demo {
    close
}";

fn solve(
    source: &str,
    offered: &[&str],
    allowed: &[(&str, &[&str])],
    events: &[&str],
    order: Order,
) -> Search {
    let mut doc = parser::parse(source).unwrap();
    let slot = &mut doc.slots[0];
    slot.allows = offered
        .iter()
        .map(|name| (Pos { line: 1, column: 1 }, (*name).into()))
        .collect();
    let goal = close_cases(&doc.decls, "demo").unwrap().remove(0).goal;
    let allowed = allowed
        .iter()
        .map(|(name, ids)| ((*name).into(), ids.iter().map(|id| (*id).into()).collect()))
        .collect();
    propose(
        source,
        &doc,
        &doc.slots[0],
        &goal,
        &events.iter().map(|e| (*e).into()).collect::<Vec<_>>(),
        &order,
        &allowed,
    )
}

fn dropped(rows: &[EventDrop]) -> Vec<(usize, &'static str)> {
    rows.iter().map(|row| (row.index, row.reason)).collect()
}

#[test]
fn drops_reference_the_original_events() {
    let search = solve(
        TWICE,
        &["step", "unused_group"],
        &[
            ("step", &["step"]),
            ("spare", &["spare"]),
            ("unused_group", &["spare"]),
        ],
        &[
            "requested (unknown a)",
            "requested (step a)",
            "batch (complete 2 2 0 0)",
            "requested (step a)",
            "requested (step vanished!0)",
            "requested (step (f a))",
            "requested (step (f (f a)))",
            "requested",
        ],
        Order::new(),
    );
    assert_eq!(
        search.proposal.unwrap().lines,
        ["use step(a)", "use step(f(a))"]
    );
    assert_eq!(
        search
            .unused_allows
            .unwrap()
            .into_iter()
            .map(|(_, name)| name)
            .collect::<Vec<_>>(),
        ["unused_group"]
    );
    assert_eq!(
        dropped(&search.unused_events),
        [(3, "duplicate"), (6, "unneeded_for_replay")]
    );
    assert_eq!(
        dropped(&search.untranslatable_events),
        [
            (0, "fact_not_offered"),
            (4, "untranslatable_arguments"),
            (7, "invalid_event"),
        ]
    );
}

#[test]
fn a_solver_candidate_requires_an_offer_in_the_source_slot() {
    let forbidden = solve(
        TWICE,
        &["step"],
        &[("step", &["step"]), ("spare", &["spare"])],
        &["requested (spare (f (f a)))"],
        Order::new(),
    );
    assert!(forbidden.proposal.is_none());
    assert!(forbidden.unused_allows.is_none());
    assert_eq!(
        dropped(&forbidden.untranslatable_events),
        [(0, "fact_not_offered")]
    );
}

#[test]
fn failed_reconstruction_reports_translatable_and_untranslatable_events() {
    let search = solve(
        TWICE,
        &["step"],
        &[("step", &["step"])],
        &["der (step x a)", "requested (step ghost)"],
        Order::from([("step".into(), vec!["x".into()])]),
    );
    assert!(search.proposal.is_none());
    assert!(search.unused_allows.is_none());
    assert_eq!(dropped(&search.unused_events), [(0, "no_checked_proposal")]);
    assert_eq!(
        dropped(&search.untranslatable_events),
        [(1, "untranslatable_arguments")]
    );
}

#[test]
fn a_nullary_allowed_clause_needs_no_instantiation_event() {
    let source = "sort A
constant a: A
predicate P(A)
spec seed() { P(a) }
postulate seed
spec demo() { P(a) }
proof demo { close }";
    let search = solve(
        source,
        &["equations"],
        &[("equations", &["seed"])],
        &[],
        Order::new(),
    );
    assert_eq!(search.proposal.unwrap().lines, ["use seed"]);
    assert_eq!(search.unused_allows.unwrap(), []);
}

#[test]
fn a_concrete_backward_use_can_introduce_a_fresh_unlinked_witness() {
    let source = "sort A
predicate P(A)
predicate Q(A)
spec back(a: A) { (forall x: A. P(a)) implies Q(a) }
postulate back
spec demo(a: A) {
    h: P(a)
    show Q(a)
}
proof demo {
    close
}";
    let search = solve(
        source,
        &["equations"],
        &[("equations", &["back"])],
        &["requested (back a)"],
        Order::new(),
    );
    let proposal = search.proposal.unwrap();
    assert_eq!(proposal.lines, ["use back(a) with xa"]);
    assert!(proposal.aliases.is_empty());
}

#[test]
fn binary_trace_reconstructs_with_projections_and_unlinked_witnesses() {
    let source = include_str!("../../../../examples/evalAgree.open.caf");
    let doc = parser::parse(source).unwrap();
    let goal = close_cases(&doc.decls, "evalAgree").unwrap().remove(2).goal;
    let slot = doc
        .slots
        .iter()
        .find(|slot| slot.case.as_deref() == Some("Binary"))
        .unwrap();
    let query = super::super::query::lower(&doc, &goal, 1000).unwrap();
    let fields = "($caffeine.field.Binary.0 (Binary o a b)) ($caffeine.field.Binary.1 (Binary o a b)) ($caffeine.field.Binary.2 (Binary o a b))";
    let events = [
        format!("requested (eval_Binary {fields} s)"),
        format!("requested (eval_Binary {fields} t)"),
        "requested (agree_forward (Binary o a b) s t)".into(),
        "requested (agree_backward a s t)".into(),
        "requested (agree_backward b s t)".into(),
        "requested (agree_forward (v3!0 t s a))".into(),
        "requested (agree_forward (v3!0 t s b))".into(),
        format!("requested (free_Binary (v3!0 t s a) {fields})"),
        format!("requested (free_Binary (v3!0 t s b) {fields})"),
    ];
    let search = propose(
        source,
        &doc,
        slot,
        &goal,
        &events,
        &query.order,
        &query.allowed,
    );
    let proposal = search
        .proposal
        .expect("Binary must replay using the candidate terms");
    assert_eq!(proposal.lines.len(), 8);
    assert_eq!(
        proposal.lines[..2],
        [
            "use eval(Binary(o, a, b), s)",
            "use eval(Binary(o, a, b), t)"
        ],
    );
    assert!(proposal.aliases.is_empty());
    assert_eq!(search.unused_allows.unwrap(), []);
    assert_eq!(
        dropped(&search.untranslatable_events),
        [
            (2, "partial_instantiation"),
            (5, "partial_instantiation"),
            (6, "partial_instantiation"),
            (7, "unlinked_solver_term"),
            (8, "unlinked_solver_term")
        ]
    );
}

#[test]
fn a_projection_requires_its_actual_constructor() {
    let source = "sort A
data Tree = Leaf(A) | Other(A)
predicate P(A)
spec seed(x: A) { P(x) }
postulate seed
spec demo(v: A) { P(v) }
proof demo { close }";
    let good = "requested (seed ($caffeine.field.Leaf.0 (Leaf v)))";
    let bad = "requested (seed ($caffeine.field.Leaf.0 (Other v)))";
    let replay = |event| {
        solve(
            source,
            &["seed"],
            &[("seed", &["seed"])],
            &[event],
            Order::new(),
        )
    };
    assert_eq!(replay(good).proposal.unwrap().lines, ["use seed(v)"]);
    let rejected = replay(bad);
    assert!(rejected.proposal.is_none());
    assert_eq!(
        dropped(&rejected.untranslatable_events),
        [(0, "untranslatable_arguments")]
    );
}
