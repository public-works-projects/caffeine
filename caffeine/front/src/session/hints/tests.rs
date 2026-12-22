use super::*;

const TWICE: &str = "sort A
function f(A) -> A
predicate P(A)
rule step(x: A) { P(x) implies P(f(x)) }
rule spare(x: A) { P(x) }
theorem demo(a: A) {
    h: P(a)
    show P(f(f(a)))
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
rule seed() { P(a) }
theorem demo() {
    show P(a)
    close
}";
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
rule back(a: A) { (forall x: A. P(a)) implies Q(a) }
theorem demo(a: A) {
    h: P(a)
    show Q(a)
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
