use super::*;
use crate::read::Reader;
use crate::syntax::Line;

fn formula(text: &str) -> Formula<'_> {
    let mut read = Reader::new(text).ok().unwrap();
    let Line::By(formula, _, _) = read.line().ok().unwrap() else {
        panic!("expected a written formula in {text}");
    };
    formula
}

fn valid(before: &str, after: &str, left: &str, right: &str) -> bool {
    let text = |part: &str| format!("{part} by refl");
    let (before, after, left, right) = (text(before), text(after), text(left), text(right));
    equivalent(
        &formula(&before),
        &formula(&after),
        &formula(&left),
        &formula(&right),
    )
}

#[test]
fn rewrites_root_and_disjoint_occurrences_in_either_direction() {
    for (before, after) in [
        ("P()", "Q()"),
        ("P() or P()", "Q() or P()"),
        ("P() or Q()", "Q() or P()"),
        ("P() implies (Q() iff R())", "Q() implies (P() iff R())"),
    ] {
        assert!(valid(before, after, "P()", "Q()"), "{before} -> {after}");
    }
}

#[test]
fn preserves_slots_and_requires_a_change() {
    for (before, after) in [
        ("P()", "P()"),
        ("P()", "R()"),
        ("P() and R()", "Q() or R()"),
        ("P() or R()", "R() or Q()"),
        ("P() or R()", "Q() or R() or P()"),
    ] {
        assert!(!valid(before, after, "P()", "Q()"), "{before} -> {after}");
    }
}

#[test]
fn replaces_only_actual_subtrees_in_the_authored_grouping() {
    assert!(valid(
        "(P() and Q()) or R()",
        "S() or R()",
        "P() and Q()",
        "S()"
    ));
    assert!(!valid(
        "P() and (Q() and R())",
        "S() and R()",
        "P() and Q()",
        "S()"
    ));
    assert!(valid(
        "(P() and Q()) and R()",
        "S() and R()",
        "P() and Q()",
        "S()"
    ));
    assert!(!valid("P()", "P() or (P() or R())", "P()", "P() or R()"));
}

#[test]
fn neither_the_slot_nor_its_siblings_may_be_regrouped() {
    let before = "(P() and (Q() and R())) or P()";
    assert!(!valid(before, "S() or P()", "(P() and Q()) and R()", "S()"));
    assert!(!valid(
        before,
        "((P() and Q()) and R()) or Q()",
        "P()",
        "Q()"
    ));
}

#[test]
fn an_explicitly_cited_change_of_grouping_is_a_real_swap() {
    let a = "(P() and Q()) and R()";
    let b = "P() and (Q() and R())";
    assert!(valid(a, b, a, b));
    assert!(!valid(a, a, a, b));
}

#[test]
fn negation_keeps_the_authored_child_and_false_is_unchanged() {
    assert!(valid("false or not P()", "false or not Q()", "P()", "Q()"));
    assert!(valid("not (P() and Q())", "not S()", "P() and Q()", "S()"));
    assert!(!valid("not (P() and Q())", "not S()", "Q() and P()", "S()"));
    assert!(!valid("not not P()", "Q()", "P()", "Q()"));
}
