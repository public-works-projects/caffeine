#![forbid(unsafe_code)]
use caffeine_steps::check_source;
use serde_json::{Value, json};

const FILE: &str = include_str!("../../examples/steps/partners.caf");
const DECL: &str = "predicate P() predicate Q() predicate R()";
fn check(src: &str) -> Value {
    serde_json::from_str(&check_source(src, src.rfind("close").unwrap())).unwrap()
}

#[test]
fn either_input_records_the_selected_witnesses() {
    let doc = check(FILE);
    assert_eq!(doc["checked"], true, "{doc}");
    let rows = &doc["scope"]["tree"]["facts"];
    for (id, reading, cited, partner) in [
        (4, "substitution", 3, 1),
        (6, "wide", 4, 5),
        (7, "wide", 6, 0),
    ] {
        assert_eq!(rows[id]["scope"], 1);
        assert_eq!(rows[id]["reading"], reading);
        assert_eq!(rows[id]["cited"], json!([cited]));
        assert_eq!(rows[id]["partners"], json!([[partner]]));
        assert_eq!(rows[id]["support"], json!([0]));
    }
    let other = FILE
        .replace("P(b) by P(a)", "P(b) by a = b")
        .replace("Q(b) by P(b)", "Q(b) by P(b) implies Q(b)")
        .replace("false by Q(b)", "false by not Q(b)");
    let doc = check(&other);
    assert_eq!(doc["checked"], true, "{doc}");
    let rows = &doc["scope"]["tree"]["facts"];
    assert_eq!(rows[4]["cited"], json!([1]));
    assert_eq!(rows[6]["partners"], json!([[4]]));
    assert_eq!(rows[7]["cited"], json!([0]));
    assert_eq!(rows[7]["partners"], json!([[6]]));
}

#[test]
fn no_implicit_instantiation_chaining_or_ignored_citation() {
    let open = include_str!("../../examples/steps/partners.open.caf");
    assert_eq!(check(open)["status"], "open");
    for src in [
        FILE.replace("P(b) by P(a)", ""),
        FILE.replace("P(a) by seed(a)", ""),
        FILE.replace("Q(b) by P(b)", "Q(b) by P(b), P(a)"),
        FILE.replace("P(b) implies Q(b) by pq(b)", "")
            .replace("close", "P(b) implies Q(b) by pq(b)\nclose"),
    ] {
        assert_eq!(check(&src)["checked"], false, "{src}");
    }
    // With `a = b` in scope, P(a) takes part in both.
    for src in [
        FILE.replace("false by Q(b)", "false by P(a)"),
        FILE.replace("Q(b) by P(b)", "Q(b) by P(a)"),
        FILE.replace("Q(b) by P(b)", "Q(b) by pq(b)\nQ(b) by P(a)"),
    ] {
        assert_eq!(check(&src)["checked"], true, "{src}");
        let apart = src
            .replace("a = b and not Q(b)", "not Q(b)")
            .replace("P(b) by P(a)", "");
        assert_eq!(check(&apart)["checked"], false, "{apart}");
    }
}

#[test]
fn remaining_slots_must_be_available_without_another_application() {
    let src = format!(
        "{DECL} postulate spec both {{ P() and Q() implies R() }}
        spec t {{ P() and Q() implies R() }} proof t {{
        assume P() and Q()
        P() and Q() implies R() by both()
        R() by Q()
        close }}"
    );
    for reason in ["P()", "Q()", "P() and Q()"] {
        let doc = check(&src.replace("R() by Q()", &format!("R() by {reason}")));
        assert_eq!(doc["checked"], true, "{doc}");
        assert_eq!(doc["scope"]["tree"]["facts"][5]["reading"], "wide");
    }
    let missing = src
        .replace("t { P() and Q()", "t { Q()")
        .replace("assume P() and Q()", "assume Q()");
    assert_eq!(check(&missing)["status"], "open");
}

#[test]
fn a_child_proof_can_be_applied_but_cannot_supply_its_own_premise() {
    let src = format!(
        "{DECL} postulate spec major {{ P() implies Q() }}
       postulate spec step {{ Q() implies R() }} postulate spec seed {{ P() }}
       spec t {{ R() }} proof t {{
       P() implies Q() by major()
       assume P()
       R() by step()
       P() by seed()
       R() by P()
       close }}"
    );
    let doc = check(&src);
    assert_eq!(doc["checked"], true, "{doc}");
    let row = &doc["scope"]["tree"]["facts"][5];
    assert_eq!(row["reading"], "discharge");
    assert_eq!(row["partners"], json!([[3, 1]]));
    assert_eq!(row["support"], json!([]));
    assert_eq!(check(&src.replace("R() by P()", ""))["checked"], true);
    for line in ["P() by seed()", "R() by step()"] {
        assert_eq!(check(&src.replace(line, ""))["checked"], false, "{line}");
    }
}

#[test]
fn equivalence_input_preserves_written_grouping() {
    let src = format!(
        "{DECL} postulate spec iff_rule {{ P() and Q() iff R() }}
        spec t {{ (P() and Q()) or P() implies (R() or P()) }} proof t {{
        P() and Q() iff R() by iff_rule()
        assume (P() and Q()) or P()
        R() or P() by (P() and Q()) or P()
        close }}"
    );
    let doc = check(&src);
    assert_eq!(doc["checked"], true, "{doc}");
    assert_eq!(doc["scope"]["tree"]["facts"][2]["reading"], "equivalence");
    let reordered = check(&src.replace("by (P() and Q())", "by (Q() and P())"));
    assert_eq!(reordered["checked"], true, "{reordered}");
    assert_eq!(reordered["scope"]["tree"]["facts"][2]["reading"], "wide");
    let missing = src.replace("by (P() and Q()) or P()", "by (Q() and P()) or Q()");
    assert_eq!(check(&missing)["status"], "open");
}

#[test]
fn an_inherited_conclusion_cannot_make_its_own_conditional_partner() {
    for result in ["Q()", "false"] {
        let src = format!(
            "{DECL}
          postulate spec license {{ P() implies R() }}
          postulate spec seed {{ P() }}
          postulate spec done {{ {result} }}
          spec t {{ {result} }} proof t {{
            P() implies R() by license()
            P() by seed()
            {result} by done()
            assume P()
            {result} by P()
            close }}"
        );
        assert_eq!(check(&src)["checked"], false, "{src}");
    }
}

#[test]
fn signed_clause_partner_views_still_need_every_slot() {
    for partner in [
        "not (P() and Q() and not R())",
        "not P() or not Q() or R()",
        "not ((P() and Q() and not R()) or not P())",
    ] {
        let src = format!(
            "{DECL}
          postulate spec clause {{ {partner} }}
          spec t {{ P() and Q() implies R() }} proof t {{
            {partner} by clause()
            assume P() and Q()
            R() by P()
            close }}"
        );
        assert_eq!(check(&src)["checked"], true, "{src}");
        let missing = src
            .replace("t { P() and Q() implies", "t { P() implies")
            .replace("assume P() and Q()", "assume P()");
        assert_eq!(check(&missing)["checked"], false, "{missing}");
    }
}

#[test]
fn an_earlier_parent_result_does_not_hide_a_real_child_proof() {
    let src = format!(
        "{DECL}
        postulate spec start {{ P() implies R() }}
        postulate spec end {{ R() implies Q() }}
        postulate spec p {{ P() }}
        postulate spec q {{ Q() }}
        spec t {{ Q() }} proof t {{
            P() by p()
            Q() by q()
            P() implies R() by start()
            assume P()
            Q() by end()
            Q() by P()
            close }}"
    );
    let doc = check(&src);
    assert_eq!(doc["checked"], true, "{doc}");
    let facts = &doc["scope"]["tree"]["facts"];
    assert_eq!(facts[5]["scope"], 0);
    assert_eq!(facts[6]["partners"], json!([[5, 3]]));
    assert_eq!(facts[6]["premise_rebinding"], json!([0, 3]));

    let late = src
        .replace("P() by p()", "")
        .replace("Q() by end()", "Q() by end()\n            P() by p()");
    let doc = check(&late);
    assert_eq!(doc["checked"], true, "{doc}");
    let facts = &doc["scope"]["tree"]["facts"];
    assert_eq!(facts[4]["scope"], 1);
    assert_eq!(facts[6]["partners"], json!([[4, 2]]));

    for replacement in ["", "Q() by q()"] {
        let doc = check(&src.replace("Q() by end()", replacement));
        assert_eq!(doc["status"], "open", "{doc}");
    }
}

#[test]
fn one_line_can_have_different_readings_at_sibling_placements() {
    let src = "sort T predicate L() predicate R() predicate F(T)
        postulate spec left(a:T,b:T) { L() implies a = b }
        postulate spec right(a:T,b:T) { R() implies (F(a) implies F(b)) }
        postulate spec seed(a:T) { F(a) }
        spec t(a:T,b:T) { (L() implies F(b)) and (R() implies F(b)) }
        proof t {
            L() implies a = b by left(a,b)
            R() implies (F(a) implies F(b)) by right(a,b)
            assume L()
            assume R()
            F(a) by seed(a)
            F(b) by F(a)
            close }";
    let doc = check(src);
    assert_eq!(doc["checked"], true, "{doc}");
    let rows = &doc["scope"]["tree"]["facts"];
    for (id, scope, reading, partner) in [
        (7, 1, "substitution", json!([[3]])),
        (8, 2, "wide", json!([[5]])),
    ] {
        assert_eq!(rows[id]["reading"], reading);
        assert_eq!(rows[id]["scope"], scope);
        assert_eq!(rows[id]["partners"], partner);
        assert_eq!(rows[id]["cited"], json!([6]));
    }
    for line in [
        "L() implies a = b by left(a,b)",
        "R() implies (F(a) implies F(b)) by right(a,b)",
    ] {
        assert_eq!(check(&src.replace(line, ""))["checked"], false);
    }
}
