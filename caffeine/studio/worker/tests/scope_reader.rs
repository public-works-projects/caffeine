//! The interface's reader of the language's answer for a cursor, built here
//! because the interface itself builds only for the browser. The reader is
//! the interface's own file, and the language's own answers are put to it.

#[allow(dead_code)]
#[path = "../../ui/src/focus.rs"]
mod focus;

#[path = "../src/scope.rs"]
mod scope;

use focus::{Point, Scope};

const SEGMENTS: &str = include_str!("../../../examples/segments.caf");
const ARITHMETIC: &str = include_str!("../../../examples/arithmetic.caf");
const SWAP: &str = include_str!("../../../examples/swap.caf");

fn read(source: &str, offset: usize) -> focus::Answer {
    focus::read(&scope::scope_json(source, offset))
}

/// The scope just after the first occurrence of `line` in `source`.
fn after(source: &str, line: &str) -> Scope {
    let offset = source.find(line).unwrap() + line.len();
    match read(source, offset).point {
        Point::Scope(scope) => scope,
        Point::Outside => panic!("outside a proof after `{line}`"),
        Point::Unavailable(error) => panic!("unavailable after `{line}`: {error}"),
    }
}

fn kinds(scope: &Scope) -> Vec<&str> {
    scope.facts.iter().map(|fact| fact.kind.as_str()).collect()
}

#[test]
fn a_checked_statement_becomes_a_fact_and_leaves_the_goals() {
    let before = after(SEGMENTS, "use step(a)");
    assert_eq!(kinds(&before), ["premise", "use"]);
    assert_eq!(before.goals[0].kind, "statement");
    assert_eq!(before.goals[0].check_index, Some(0));
    let checked = after(SEGMENTS, "close P(f(a))");
    assert_eq!(kinds(&checked), ["premise", "use", "statement"]);
    assert_eq!(checked.goals.len(), 1);
    assert_eq!(checked.goals[0].check_index, None);
    let fact = checked.facts[2].span.unwrap();
    assert_eq!(&SEGMENTS[fact.range()], "close P(f(a))");
}

#[test]
fn a_dot_withdraws_the_offers_and_keeps_the_facts() {
    let before = after(SEGMENTS, "close P(f(a))");
    let reset = after(SEGMENTS, "    .");
    assert_eq!(before.allows.len(), 1);
    assert!(reset.allows.is_empty());
    assert_eq!(reset.facts, before.facts);
}

#[test]
fn the_focus_is_the_innermost_arm_or_the_whole_proof() {
    let arm = after(SWAP, "use countdown(m, k)");
    assert_eq!(
        (arm.focus.spec.as_str(), arm.focus.label()),
        ("countdown", "countdown · S".to_owned())
    );
    let text = &SWAP[arm.focus.span.range()];
    assert!(text.starts_with("S(k) {") && text.ends_with('}'));
    let proof = after(SWAP, "allow turn");
    assert!(proof.focus.path.is_empty());
    let text = &SWAP[proof.focus.span.range()];
    assert!(text.starts_with("proof countdown {") && text.ends_with("}\n}"));
}

#[test]
fn a_cursor_in_no_proof_and_a_text_that_does_not_parse_are_told_apart() {
    assert!(matches!(read(SWAP, 0).point, Point::Outside));
    let broken = SWAP.replace("match n {", "match n");
    let offset = broken.find("allow turn").unwrap();
    assert!(matches!(read(&broken, offset).point, Point::Unavailable(error) if !error.is_empty()));
}

#[test]
fn a_use_is_named_as_written_and_leads_to_its_spec() {
    let scope = after(SEGMENTS, "use step(f(a))");
    let origins: Vec<_> = scope.facts.iter().map(|fact| fact.origin()).collect();
    let step = |argument: &str| Some(format!("step({argument})"));
    assert_eq!(origins, [None, step("a"), None, step("f(a)")]);
    let spec = scope.declared("step").unwrap();
    // The place is that of the word `spec`, also after `postulate`.
    let line = SEGMENTS.lines().nth(spec.line - 1).unwrap();
    let from: String = line.chars().skip(spec.column - 1).collect();
    assert!(from.starts_with("spec step("), "{line}");
    assert!(scope.declared("h").is_none());
}

#[test]
fn a_rejected_step_is_a_place_in_the_text_wherever_the_cursor_is() {
    assert_eq!(read(SEGMENTS, SEGMENTS.len() - 3).stopped, None);
    let broken = SEGMENTS.replace("close P(f(a))", "close P(f(f(f(a))))");
    let stopped = read(&broken, broken.rfind("close").unwrap()).stopped;
    assert_eq!(&broken[stopped.unwrap().range()], "close P(f(f(f(a))))");
}

#[test]
fn working_that_refutes_the_goal_is_private_to_it() {
    let proof = ARITHMETIC.find("proof weighted").unwrap();
    let close = proof + ARITHMETIC[proof..].find("\n    close\n").unwrap() + 5;
    let Point::Scope(scope) = read(ARITHMETIC, close).point else {
        panic!("no scope at the close of weighted");
    };
    let private: Vec<_> = scope
        .facts
        .iter()
        .filter(|fact| fact.local_to_goal)
        .collect();
    assert_eq!(private.len(), 1);
    assert_eq!(private[0].label.as_deref(), Some("working1"));
}

/// A formula is shown without the brackets the language prints round the
/// whole of it, and only those.
#[test]
fn only_the_brackets_round_a_whole_formula_are_left_out() {
    assert_eq!(
        focus::bare("(P(a) implies P(f(a)))"),
        "P(a) implies P(f(a))"
    );
    assert_eq!(focus::bare("P(a)"), "P(a)");
    assert_eq!(focus::bare("(a + b) <= (c + d)"), "(a + b) <= (c + d)");
    assert_eq!(focus::bare("((a))"), "(a)");
    assert_eq!(focus::bare("(a"), "(a");
    assert_eq!(focus::bare("()"), "");
    let scope = after(SEGMENTS, "use step(f(a))");
    let shown: Vec<_> = scope
        .facts
        .iter()
        .map(|fact| focus::bare(&fact.text))
        .collect();
    assert!(shown.iter().all(|text| !text.is_empty()), "{shown:?}");
}
