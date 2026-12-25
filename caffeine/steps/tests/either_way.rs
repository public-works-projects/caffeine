#![forbid(unsafe_code)]
//! When a citation takes part although another route exists.
use caffeine_steps::check_source;
use serde_json::Value;
use std::fmt::Write;

fn check(src: &str) -> Value {
    serde_json::from_str(&check_source(src, src.rfind("close").unwrap())).unwrap()
}

// State the rows from postulates, then `claim by reason`.
fn line(rows: &[&str], claim: &str, reason: &str) -> Value {
    lines(rows, claim, &format!("{claim} by {reason}"))
}

fn lines(rows: &[&str], claim: &str, proof: &str) -> Value {
    let mut src = "predicate A predicate B predicate C predicate R\n".to_owned();
    for (i, row) in rows.iter().enumerate() {
        writeln!(src, "postulate spec r{i} {{ {row} }}").unwrap();
    }
    writeln!(src, "spec t {{ {claim} }}\nproof t {{").unwrap();
    for (i, row) in rows.iter().enumerate() {
        writeln!(src, "{row} by r{i}").unwrap();
    }
    writeln!(src, "{proof}\nclose }}").unwrap();
    check(&src)
}

fn takes_part(rows: &[&str], claim: &str, reason: &str) {
    let doc = line(rows, claim, reason);
    assert_eq!(doc["checked"], true, "{rows:?} {claim} by {reason}: {doc}");
}

fn idle(rows: &[&str], claim: &str, reason: &str) {
    let doc = line(rows, claim, reason);
    assert_eq!(doc["status"], "open", "{rows:?} {claim} by {reason}");
    let message = doc["error"]["message"].as_str().unwrap();
    assert!(message.contains("plays no part"), "{message}");
}

#[test]
fn a_split_whose_sides_both_use_their_case() {
    let ada = ["B implies (A iff B)", "not B implies not (A iff B)"];
    takes_part(&ada, "A", "lem(B)");
    takes_part(&["A implies R", "B implies R", "A or B"], "R", "A or B");
}

#[test]
fn a_split_with_only_one_side_using_its_case() {
    takes_part(&["A implies R", "R"], "R", "lem(A)");
    takes_part(&["A implies R", "R", "A or B"], "R", "A or B");
}

#[test]
fn a_split_whose_sides_use_no_case_is_idle() {
    idle(&["R"], "R", "lem(A)");
    idle(&["R", "A"], "R", "lem(A)");
    idle(&["R", "A or B"], "R", "A or B");
    // A side that cannot arise does not count as using its case.
    idle(&["R", "A or B", "not A"], "R", "A or B");
}

#[test]
fn both_written_parts_of_a_row_can_be_used() {
    takes_part(&["(A implies B) and B", "A"], "B", "A");
    takes_part(&["(A or B) and A", "not B"], "A", "not B");
}

#[test]
fn every_written_alternative_can_be_ruled_out() {
    takes_part(&["(A and B) or A", "not B"], "A", "not B");
    takes_part(&["not (B and (B or A))", "A or B"], "not B", "A or B");
}

#[test]
fn modus_ponens_when_the_premise_mentions_the_result() {
    let premise = "not C or A";
    takes_part(&[premise, "(not C or A) implies C"], "C", premise);
    let nested = "A implies ((not C or B) implies C)";
    takes_part(&["A", nested, "not C or B"], "C", "not C or B");
}

#[test]
fn one_written_part_of_the_claim_is_enough() {
    takes_part(&["A implies B", "B"], "(A implies B) and B", "A implies B");
    idle(&["A", "B"], "A", "B");
}

#[test]
fn without_forcing_each_side_needs_one_row_of_its_own() {
    let one = ["A implies (B iff C)", "not A implies not (B iff not C)"];
    takes_part(&[one[0], one[1], "C"], "B", "lem(A)");
    // Under each case the result still needs a chain of rows.
    let chain = ["A or B", "A implies (C or R)", "B implies (C or R)"];
    let rows = [&chain[..], &["A implies not C", "B implies not C"]].concat();
    let doc = line(&rows, "R", "A or B");
    assert_eq!(doc["status"], "open", "{doc}");
}

#[test]
fn a_part_the_others_make_redundant_can_still_be_used() {
    let rows = ["A implies B", "B implies C", "A implies not C"];
    let proof = "assume A\nassume B\nA implies C by A implies B implies C\n\
                 C by A implies C\nfalse by lnc(C)";
    let doc = lines(&rows, "not A", proof);
    assert_eq!(doc["checked"], true, "{doc}");
}

#[test]
fn a_row_with_fewer_alternatives_supplies_a_wider_choice_but_false_does_not() {
    let gives = ["A implies R", "B implies R", "C implies R"];
    let wide = [&gives[..], &["A or B"]].concat();
    let doc = line(&wide, "R", "A or B or C");
    assert_eq!(doc["status"], "checked", "{doc}");
    let absurd = [&gives[..], &["false"]].concat();
    let doc = line(&absurd, "R", "A or B or C");
    assert_eq!(doc["status"], "open", "{doc}");
}

#[test]
fn one_row_with_both_parts_supplies_an_implication_to_them() {
    for given in ["A or B", "A", "not A"] {
        let rule = format!("({given}) implies (C and R)");
        // The rule itself is never stated as a row. Its condition is known
        // before it is supposed, so nothing is discharged.
        let doc = check(&format!(
            "predicate A predicate B predicate C predicate R\n\
             postulate spec g {{ {given} }}\npostulate spec r {{ {rule} }}\nspec t {{ {rule} }}\nproof t {{\n\
             {given} by g\nassume {given}\nC and R by r\nC and R by {rule}\nclose }}"
        ));
        assert_eq!(doc["checked"], true, "{doc}");
    }
}
