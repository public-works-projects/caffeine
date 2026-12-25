#![forbid(unsafe_code)]
//! Long proofs of short lines stay within the limits.
use caffeine_steps::check_source;
use serde_json::Value;
use std::fmt::Write;

const LINKS: usize = 80;

fn check(rows: &str, goal: &str, lines: &[String]) {
    let mut src = String::from("predicate Q\n");
    for i in 0..=LINKS {
        writeln!(src, "predicate P{i}").unwrap();
    }
    writeln!(src, "spec t {{ ({rows}) implies ({goal}) }}").unwrap();
    writeln!(src, "proof t {{\nassume {rows}").unwrap();
    for line in lines {
        writeln!(src, "{line}").unwrap();
    }
    src.push_str("close\n}");
    let doc = check_source(&src, src.rfind("close").unwrap());
    let doc: Value = serde_json::from_str(&doc).unwrap();
    assert_eq!(doc["checked"], true, "{}", doc["error"]);
}

fn rows(row: impl Fn(usize) -> String) -> String {
    (0..LINKS).map(row).collect::<Vec<_>>().join(" and ")
}

#[test]
fn lines_that_are_conjunctions() {
    let rows = rows(|i| format!("(not P{i} or not Q or P{})", i + 1));
    let mut lines = vec!["assume P0 and Q".to_owned()];
    lines.extend((0..LINKS).map(|i| format!("P{} and Q by P{i} and Q", i + 1)));
    check(
        &rows,
        &format!("(P0 and Q) implies (P{LINKS} and Q)"),
        &lines,
    );
}

#[test]
fn lines_that_are_disjunctions() {
    let rows = rows(|i| format!("(not P{i} or P{})", i + 1));
    let mut lines = vec!["assume P0 or Q".to_owned()];
    lines.extend((0..LINKS).map(|i| format!("P{} or Q by P{i} or Q", i + 1)));
    check(&rows, &format!("(P0 or Q) implies (P{LINKS} or Q)"), &lines);
}

#[test]
fn lines_that_are_implications() {
    let rows = rows(|i| format!("(not P{i} or P{})", i + 1));
    let line = |i| format!("P0 implies P{} by not P{i} or P{}", i + 1, i + 1);
    let lines: Vec<_> = (1..LINKS).map(line).collect();
    check(&rows, &format!("P0 implies P{LINKS}"), &lines);
}
