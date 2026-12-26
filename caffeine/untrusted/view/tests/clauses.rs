#![forbid(unsafe_code)]
use caffeine_view::check_source;
use serde_json::{Value, json};

const FILE: &str = include_str!("../../../examples/clauses.caf");
const DECL: &str = "predicate P() predicate Q() predicate R()";

fn check(src: &str) -> Value {
    serde_json::from_str(&check_source(src, src.rfind("close").unwrap())).unwrap()
}

#[test]
fn clauses_validate_demands_without_publishing_a_rewrite_or_opening() {
    let doc = check(FILE);
    assert_eq!(doc["checked"], true, "{doc}");
    let facts = doc["scope"]["tree"]["facts"].as_array().unwrap();
    let labels: Vec<_> = facts.iter().map(|f| f["formula"].clone()).collect();
    assert_eq!(json!(labels), json!(["not P(a) or Q(a)", "P(a)", "R(a)"]));
    assert_eq!(facts[2]["scope"], 1);
    assert_eq!(facts[2]["support"], json!([1]));
    let wrong_source = FILE.replace("and Q(a)) by excl", "or Q(a)) by excl");
    let wrong = check(&wrong_source);
    assert_eq!(wrong["status"], "open");
    assert_eq!(
        wrong["error"]["span"]["start"],
        wrong_source.find("not (P(a) or Q(a)) by excl").unwrap()
    );
    // The two other proofs do not need the broken one.
    let proved = wrong["specs"].as_array().unwrap().iter();
    let proved: Vec<_> = proved.map(|spec| &spec["name"]).collect();
    assert_eq!(proved, ["backwards", "hidden"]);
    for src in [
        FILE.replace("not Q(a) implies not P(a)", "Q(a) implies not P(a)")
            .replace("assume not Q(a)", "assume Q(a)"),
        FILE.replace("not P(a) or Q(a) by pq(a)", ""),
        FILE.replace("P(a) implies R(a)", "R(a)"),
    ] {
        assert_eq!(check(&src)["checked"], false, "{src}");
    }
}

#[test]
fn a_local_negative_citation_can_project_without_drawing_both_parts() {
    let src = format!(
        "{DECL} postulate spec none {{ not (P() or Q()) }}
        spec t {{ not P() }} proof t {{
        not (P() or Q()) by none()
        not P() by not (P() or Q())
        close }}"
    );
    let doc = check(&src);
    assert_eq!(doc["checked"], true, "{doc}");
    assert_eq!(doc["scope"]["tree"]["facts"].as_array().unwrap().len(), 2);
    assert_eq!(
        check(&src.replace("not P() by not (P() or Q())", ""))["checked"],
        true
    );
    assert_eq!(
        check(&src.replace("not P() by", "not R() by"))["checked"],
        false
    );
}

#[test]
fn wide_cuts_handle_contraction_and_distribution_without_changing_the_target() {
    for (left, right, valid) in [
        ("P() implies Q()", "not Q() implies not P()", true),
        ("P() implies false", "not P()", true),
        ("not not Q()", "Q()", true),
        ("P() implies (Q() implies false)", "not (P() and Q())", true),
        (
            "P() implies (Q() and R())",
            "(P() implies Q()) and (P() implies R())",
            true,
        ),
        (
            "P() implies (Q() and R())",
            "(P() implies Q()) and (Q() implies R())",
            false,
        ),
        ("P() or P()", "P()", true),
        ("P()", "P() and P()", true),
        ("P()", "P() or (P() and Q())", true),
        ("P() or not P()", "not false", false),
    ] {
        let src = format!(
            "{DECL} postulate spec rule {{ {left} }}
        spec t {{ {right} }} proof t {{ {right} by rule()\nclose }}"
        );
        let result = check(&src);
        assert_eq!(result["checked"], valid, "{src}");
        if valid {
            let facts = result["scope"]["tree"]["facts"].as_array().unwrap();
            assert_eq!(facts[0]["reason"], "rule");
            assert_eq!(facts[0]["formula"], result["specs"][0]["statement"]);
        } else {
            assert!(
                result["scope"]["tree"]["facts"]
                    .as_array()
                    .unwrap()
                    .is_empty()
            );
        }
    }
}

#[test]
fn a_clash_needs_both_witnesses() {
    let src = format!(
        "{DECL} postulate spec yes {{ Q() }} postulate spec no {{ not Q() }}
        spec t {{ false }} proof t {{
        Q() by yes()
        not Q() by no()
        false by lnc(Q())
        close }}"
    );
    let doc = check(&src);
    assert_eq!(doc["checked"], true, "{doc}");
    for line in ["Q() by yes()", "not Q() by no()"] {
        assert_eq!(check(&src.replace(line, ""))["checked"], false);
    }
    // `close` needs no line for a goal that its rows force.
    let unwritten = check(&src.replace("false by lnc(Q())", ""));
    assert_eq!(unwritten["checked"], true, "{unwritten}");
    assert_eq!(
        check(&src.replace("lnc(Q())", "lnc(R())"))["checked"],
        false
    );
    let wide = check(&src.replace("lnc(Q())", "no()"));
    assert_eq!(wide["checked"], true, "{wide}");
    assert_eq!(wide["scope"]["tree"]["facts"][2]["partners"], json!([[0]]));
    assert_eq!(wide["scope"]["tree"]["facts"][2]["reason"], "no");
    assert_eq!(check(&src.replace("lnc(Q())", "R()"))["status"], "open");
}

#[test]
fn atomic_citations_can_change_spelling_only_after_their_proof() {
    let src = format!(
        "{DECL} postulate spec yes {{ Q() }}
        spec t {{ not not Q() }} proof t {{
        Q() by yes()
        not not Q() by Q()
        close }}"
    );
    assert_eq!(check(&src)["checked"], true);
    assert_eq!(check(&src.replace("Q() by yes()", ""))["status"], "open");
    let eq = "sort A spec t(x: A) { not not (x = x) }
    proof t { x = x by refl
    not not (x = x) by x = x
    close }";
    assert_eq!(check(eq)["checked"], true);
    assert_eq!(check(&eq.replace("x = x by refl", ""))["status"], "open");
}

#[test]
fn validation_keeps_hidden_directions_and_negative_conjunctions_out_of_the_tree() {
    let iff = format!(
        "{DECL} postulate spec k {{ not not (P() iff Q()) }}
        spec t {{ P() iff Q() }} proof t {{
        not not (P() iff Q()) by k()
        close }}"
    );
    let doc = check(&iff);
    assert_eq!(doc["checked"], true, "{doc}");
    assert_eq!(doc["scope"]["tree"]["facts"].as_array().unwrap().len(), 1);
    assert_eq!(check(&iff.replace("not not", "not"))["status"], "open");
    let neg = format!(
        "{DECL} postulate spec a {{ not P() }} postulate spec b {{ not Q() }}
        spec t {{ not (P() or Q()) }} proof t {{
        not P() by a()
        not Q() by b()
        close }}"
    );
    assert_eq!(check(&neg)["checked"], true);
    assert_eq!(check(&neg.replace("not Q() by b()", ""))["status"], "open");
}

#[test]
fn a_whole_iff_can_be_cited_without_rewriting_an_unrelated_fact() {
    let src = format!(
        "{DECL} postulate spec k {{ P() iff Q() }}
        spec t {{ not not (P() iff Q()) }} proof t {{
        P() iff Q() by k()
        not not (P() iff Q()) by P() iff Q()
        close }}"
    );
    assert_eq!(check(&src)["checked"], true);
    assert_eq!(
        check(&src.replace("P() iff Q() by k()", ""))["status"],
        "open"
    );
}

#[test]
fn a_clash_cannot_pool_sibling_witnesses() {
    let src = format!(
        "{DECL} postulate spec pos {{ P() implies R() }}
        postulate spec neg {{ Q() implies not R() }}
        spec t {{ false }} proof t {{
        P() implies R() by pos()
        Q() implies not R() by neg()
        assume P()
        assume Q()
        false by lnc(R())
        close }}"
    );
    let doc = check(&src);
    assert_eq!(doc["status"], "open", "{doc}");
    assert!(
        doc["error"]["message"]
            .as_str()
            .unwrap()
            .contains("one scope")
    );
}

#[test]
fn hidden_directions_require_a_real_assumption_or_a_checked_explicit_use() {
    let src = format!(
        "{DECL} postulate spec k {{ not not (P() iff Q()) }}
        postulate spec qr {{ Q() implies R() }}
        spec t {{ P() implies R() }} proof t {{
        not not (P() iff Q()) by k()
        assume P()
        R() by qr()
        close }}"
    );
    let doc = check(&src);
    assert_eq!(doc["checked"], true, "{doc}");
    assert_eq!(doc["scope"]["tree"]["facts"].as_array().unwrap().len(), 3);
    assert_eq!(check(&src.replace("assume P()", ""))["status"], "open");
    assert_eq!(
        check(&src.replace("R() by qr()", "Q() by P() implies Q()\nR() by qr()"))["checked"],
        true
    );
}

#[test]
fn projected_alternatives_also_weaken_without_needing_written_groups() {
    for fact in ["not not (P() iff Q())", "not (P() and not Q()) and R()"] {
        let src = format!(
            "{DECL} predicate S() postulate spec k {{ {fact} }}
        spec t {{ not P() or Q() or S() }} proof t {{
        {fact} by k()
        close }}"
        );
        assert_eq!(check(&src)["checked"], true, "{src}");
        assert_eq!(
            check(&src.replace("or Q() or S()", "or S()"))["checked"],
            false
        );
    }
}
