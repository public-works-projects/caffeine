//! The interface's reader of the language's answer for a cursor, built here
//! because the interface itself builds only for the browser. The reader is
//! the interface's own file, and the language's own answers are put to it.

#[allow(dead_code)]
#[path = "../../ui/src/focus.rs"]
mod focus;

use caffeine_front::service::scope_source;
use focus::{Point, Scope, read};

const SEGMENTS: &str = include_str!("../../ui/examples/segments.caf");
const SWAP: &str = include_str!("../../../examples/swap.caf");

/// The scope just after the first occurrence of `line` in `source`.
fn after(source: &str, line: &str) -> Scope {
    let offset = source.find(line).unwrap() + line.len();
    match read(&scope_source(source, offset)) {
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
        ("countdown", "countdown · case S".to_owned())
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
    assert!(matches!(read(&scope_source(SWAP, 0)), Point::Outside));
    let broken = SWAP.replace("match n {", "match n");
    let offset = broken.find("allow turn").unwrap();
    assert!(
        matches!(read(&scope_source(&broken, offset)), Point::Unavailable(error) if !error.is_empty())
    );
}
