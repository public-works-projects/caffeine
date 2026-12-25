#![forbid(unsafe_code)]

use caffeine_steps::check_source;
use serde_json::{Value, json};

const PREDICATES: &str = "predicate A() predicate B() predicate C() predicate D()
    predicate F() predicate R() predicate S() predicate W() predicate X() predicate Y()";

fn at(source: &str, cursor: usize) -> Value {
    serde_json::from_str(&check_source(source, cursor)).unwrap()
}

fn check(source: &str) -> Value {
    at(source, source.rfind("close").unwrap())
}

fn facts(report: &Value) -> &[Value] {
    report["scope"]["tree"]["facts"].as_array().unwrap()
}

fn last(report: &Value) -> &Value {
    facts(report).last().unwrap()
}

fn program(rows: &[&str], goal: &str, lines: &str) -> String {
    let mut source = format!("{PREDICATES}\n");
    for (index, row) in rows.iter().enumerate() {
        source += &format!("postulate spec r{index} {{ {row} }}\n");
    }
    source += &format!("spec t {{ {goal} }}\nproof t {{\n");
    for (index, row) in rows.iter().enumerate() {
        source += &format!("    {row} by r{index}()\n");
    }
    source + lines + "\n    close\n}\n"
}

#[test]
fn an_unavailable_or_disconnected_citation_refuses_the_line() {
    let rows = ["D()", "A()", "A() implies R()"];
    let source = program(&rows, "R()", "    R() by D()");
    let report = check(&source);
    assert_eq!(report["status"], "open", "{report}");
    assert_eq!(report["error"]["message"], "D plays no part in reaching R.");
    assert_eq!(facts(&report).len(), rows.len());

    let absent = check(&program(&rows[1..], "R()", "    R() by D()"));
    assert_eq!(absent["status"], "open", "{absent}");
    assert_eq!(absent["error"]["message"], "Still need D before using it");
    assert_ne!(absent["error"]["message"], report["error"]["message"]);
}

#[test]
fn a_citation_can_take_part_even_with_another_complete_route() {
    let rows = ["D()", "A()", "A() implies R()", "D() implies R()"];
    let report = check(&program(&rows, "R()", "    R() by D()"));
    assert_eq!(report["checked"], true, "{report}");
    let row = last(&report);
    assert_eq!(row["cited"], json!([0]));
    assert_eq!(row["partners"], json!([[3]]));
    assert_eq!(row["notices"], json!([]));
}

#[test]
fn a_supported_detour_to_an_established_fact_gets_an_occurrence_notice() {
    let rows = ["A()", "D()", "(A() and D()) implies B()", "B() implies A()"];
    let line = "A() by D()";
    let source = format!("// λ\n{}", program(&rows, "A()", &format!("    {line}")));
    let start = source.find(line).unwrap();
    assert_eq!(
        facts(&at(&source, start + line.len() - 1)).len(),
        rows.len()
    );

    let report = check(&source);
    assert_eq!(report["checked"], true, "{report}");
    let row = last(&report);
    assert_eq!(row["cited"], json!([1]));
    assert_eq!(row["partners"], json!([[0], [2], [3]]));
    let notice = &row["notices"][0];
    assert_eq!(notice["code"], "already_in_scope");
    assert_eq!(notice["message"], "A is already in scope");
    assert_eq!(
        notice["span"],
        json!({"start": start, "end": start + line.len()})
    );
    assert_eq!(notice["witnesses"], json!([0]));

    let no_route = check(&program(&rows[..2], "A()", "    A() by D()"));
    assert_eq!(no_route["status"], "open", "{no_route}");
    assert_eq!(facts(&no_route).len(), 2);
}

#[test]
fn an_already_in_scope_notice_needs_every_part_from_the_earlier_prefix() {
    let source = format!(
        "{PREDICATES}
        postulate spec x {{ X() }}
        postulate spec y {{ Y() }}
        postulate spec xy {{ X() and Y() }}
        spec t {{ X() and Y() }}
        proof t {{
            X() by x()
            Y() by y()
            X() and Y() by xy()
            close
        }}"
    );
    for (input, expected) in [
        (&source, json!([0, 1])),
        (&source.replace("Y() by y()", ""), Value::Null),
    ] {
        let report = check(input);
        assert_eq!(report["checked"], true, "{report}");
        let joint = facts(&report).iter().find(|f| f["reason"] == "xy").unwrap();
        assert_eq!(joint["notices"][0]["witnesses"], expected);
        assert!(
            facts(&report)
                .iter()
                .filter(|row| row["reason_kind"] == "conjunct")
                .all(|row| row["notices"].is_null())
        );
    }
}

#[test]
fn inherited_results_warn_only_for_a_complete_vacuous_cover() {
    let source = format!(
        "{PREDICATES}
        postulate spec root {{ R() }}
        postulate spec link {{ A() implies R() }}
        spec t {{ (A() implies R()) and (not A() implies R()) }}
        proof t {{
            R() by root()
            assume A()
            assume not A()
            R() by lem(A())
            close
        }}"
    );
    let report = check(&source);
    assert_eq!(report["checked"], true, "{report}");
    let row = last(&report);
    assert_eq!(row["reading"], "cover");
    let warning = row["notices"]
        .as_array()
        .unwrap()
        .iter()
        .find(|item| item["code"] == "vacuous_cover")
        .expect("cover warning");
    assert_eq!(warning["severity"], "warning");
    assert_eq!(warning["witnesses"], json!([0]));
    assert_eq!(warning["assumptions"], json!([1, 2]));
    assert_eq!(
        warning["message"],
        "Both cases use the earlier proof of R. Neither assumption is needed."
    );
    assert_eq!(
        check(&source.replace("assume not A()", ""))["status"],
        "open"
    );
    let mixed = check(&source.replace("assume A()", "A() implies R() by link()\nassume A()"));
    assert_eq!(mixed["checked"], true, "{mixed}");
    assert!(
        last(&mixed)["notices"]
            .as_array()
            .unwrap()
            .iter()
            .all(|item| item["code"] != "vacuous_cover")
    );
}

#[test]
fn a_wide_derivation_never_publishes_an_unwritten_intermediate() {
    let rows = ["A()", "A() implies B()", "B() implies R()"];
    let report = check(&program(&rows, "R()", "    R() by A()"));
    assert_eq!(report["checked"], true, "{report}");
    let expected = ["A", "A implies B", "B implies R", "R"];
    let actual: Vec<_> = facts(&report)
        .iter()
        .map(|fact| fact["formula"].as_str().unwrap())
        .collect();
    assert_eq!(actual, expected);

    let missing = check(&program(&rows, "R()", "    R() by A()\n    R() by B()"));
    assert_eq!(missing["status"], "open", "{missing}");
    assert_eq!(facts(&missing).len(), expected.len());
    assert_eq!(last(&missing)["reason"], "A");
}

#[test]
fn k8_uses_the_common_guard_and_refuses_when_it_is_missing() {
    let joint = "(S() and W()) implies (X() and Y())";
    let divided = ["(S() and W()) implies X()", "(S() and W()) implies Y()"];
    let denial = "not (X() and Y())";
    let line = "    not S() by not (X() and Y())";
    for mut rows in [vec![joint, denial], vec![divided[0], divided[1], denial]] {
        let missing = check(&program(&rows, "not S()", line));
        assert_eq!(missing["status"], "open", "{missing}");
        rows.push("W()");
        let report = check(&program(&rows, "not S()", line));
        assert_eq!(report["checked"], true, "{report}");
        assert_eq!(last(&report)["formula"], "not S");
        assert_eq!(last(&report)["notices"], json!([]));
    }
}

#[test]
fn a_guard_can_overlap_an_atom_inside_the_named_compound() {
    let denial = "not ((A() or B()) iff C())";
    let guarded = "not A() implies ((A() or B()) iff C())";
    let line = "    A() by not ((A() or B()) iff C())";
    let report = check(&program(&[guarded, denial], "A()", line));
    assert_eq!(report["checked"], true, "{report}");
    let open = check(&program(&[denial], "A()", line));
    assert_eq!(open["status"], "open", "{open}");
}

const FLAT_PAIRS: [&str; 6] = [
    "A() or B()",
    "C() or D()",
    "(A() and C()) implies F()",
    "(A() and D()) implies F()",
    "(B() and C()) implies F()",
    "(B() and D()) implies F()",
];

#[test]
fn grouped_pairs_force_the_result_but_flat_pairs_need_cover() {
    let line = "    F() by A() or B()";
    let grouped = [
        "A() or B()",
        "C() or D()",
        "((A() or B()) and (C() or D())) implies F()",
    ];
    assert_eq!(check(&program(&grouped, "F()", line))["checked"], true);
    let report = check(&program(&FLAT_PAIRS, "F()", line));
    assert_eq!(report["status"], "open", "{report}");
    assert_eq!(facts(&report).len(), FLAT_PAIRS.len());
}

#[test]
fn four_guarded_cases_do_not_give_a_unit_to_start_propagation() {
    let square = [
        "(A() and B()) implies F()",
        "(A() and not B()) implies F()",
        "(not A() and B()) implies F()",
        "(not A() and not B()) implies F()",
    ];
    let report = check(&program(
        &square,
        "F()",
        "    F() by (A() and B()) implies F()",
    ));
    assert_eq!(report["status"], "open", "{report}");
    assert_eq!(facts(&report).len(), square.len());
}

#[test]
fn explicit_cover_of_flat_pairs_checks_all_required_inputs() {
    let lines = "    assume A()\n    assume B()\n    assume C()\n    assume D()
        F() by C() or D()
        F() by A() or B()";
    let mut source = program(&FLAT_PAIRS, "F()", lines);
    for (index, (outer, inner)) in [("A", "C"), ("A", "D"), ("B", "C"), ("B", "D")]
        .into_iter()
        .enumerate()
    {
        let name = format!("r{}()", index + 2);
        let grouped = format!("({outer}() and {inner}()) implies F() by {name}");
        let curried = format!("{outer}() implies ({inner}() implies F()) by {name}");
        source = source.replace(&grouped, &curried);
    }
    let report = check(&source);
    assert_eq!(report["checked"], true, "{report}");
    assert_eq!(last(&report)["reading"], "cover");
    for omitted in [
        "C() or D() by r1()",
        "A() implies (D() implies F()) by r3()",
    ] {
        let open = check(&source.replace(omitted, ""));
        assert_eq!(open["status"], "open", "{open}");
    }
}

fn budget_program(groups: usize) -> String {
    let mut source = String::new();
    let mut parts = vec![];
    for index in 0..groups {
        source += &format!("predicate A{index}() predicate B{index}()\n");
        parts.push(format!("(A{index}() and B{index}())"));
    }
    let goal = parts.join(" or ");
    source
        + &format!(
            "predicate R()
        postulate spec seed {{ R() }}
        postulate spec large {{ R() implies ({goal}) }}
        spec t {{ {goal} }}
        proof t {{
            R() by seed()
            {goal} by large()
            close
        }}"
        )
}

// Each pair is settled only by trying both its sides, and the last row
// needs every pair at once. No order of cuts avoids the product.
fn cut_program(pairs: usize) -> String {
    let (mut head, mut rows) = (String::new(), String::new());
    let (mut goal, mut all) = (vec![], vec![]);
    for i in 0..pairs {
        head += &format!(
            "predicate A{i}() predicate B{i}() predicate P{i}()
            postulate spec a{i} {{ A{i}() or P{i}() }}
            postulate spec b{i} {{ B{i}() or P{i}() }}\n"
        );
        rows += &format!("A{i}() or P{i}() by a{i}()\nB{i}() or P{i}() by b{i}()\n");
        goal.push(format!("(A{i}() and B{i}())"));
        all.push(format!("P{i}()"));
    }
    let (goal, all) = (goal.join(" or "), all.join(" and "));
    format!(
        "{head} postulate spec z {{ not ({all}) }}
        spec t {{ {goal} }} proof t {{ {rows} {goal} by z()
        close }}"
    )
}

#[test]
fn exhausting_the_line_budget_never_publishes_a_partial_result() {
    assert_eq!(check(&budget_program(12))["checked"], true);
    let small = check(&cut_program(3));
    assert_eq!(small["checked"], true, "{small}");
    let source = cut_program(9);
    let report = check(&source);
    assert_eq!(report["status"], "unsupported", "{report}");
    assert_eq!(
        report["error"]["message"],
        "Too much work for one step. State an intermediate result or divide the formula."
    );
    let start = report["error"]["span"]["start"].as_u64().unwrap() as usize;
    assert!(source[start..].starts_with("(A0() and B0())"));
    assert_eq!(facts(&report).len(), 18);
    assert_eq!(last(&report)["formula"], "B8 or P8");
}

// With B alone true all postulates hold and R is false. A slice
// using A or B cannot license discharge of A or (B and C).
#[test]
fn a_partial_citation_cannot_supply_a_whole_cover_outside_its_scope() {
    let src = "
predicate A()
predicate B()
predicate C()
predicate K()
predicate J()
predicate R()
postulate spec base() { A() or B() }
postulate spec doors() { K() implies ((A() implies J()) and ((B() and C()) implies J())) }
postulate spec left() { A() implies R() }
postulate spec right() { B() and C() implies R() }
postulate spec more() { K() implies (not A() and (A() or C()) and (B() implies R())) }
spec t() { R() }
proof t {
    A() or B() by base()
    K() implies ((A() implies J()) and ((B() and C()) implies J())) by doors()
    assume K()
    assume A()
    assume B() and C()
    R() by left()
    R() by right()
    K() implies (not A() and (A() or C()) and (B() implies R())) by more()
    R() by A() or (B() and C())
    close
}
";
    let doc = check(src);
    assert_eq!(doc["status"], "open", "{doc}");
    assert!(
        facts(&doc)
            .iter()
            .filter(|r| r["formula"] == "R")
            .all(|r| r["support"] != json!([]))
    );
}

#[test]
fn oversized_premise_does_not_block_a_complete_independent_proof() {
    let generated = budget_program(13);
    let (decl, rest) = generated.split_once("predicate R()").unwrap();
    let goal = rest
        .split_once("spec t { ")
        .unwrap()
        .1
        .split_once(" }")
        .unwrap()
        .0;
    let src = format!(
        "{decl}
        predicate P() predicate R()
        postulate spec heavy {{ {goal} }}
        postulate spec p {{ P() }}
        postulate spec r {{ P() implies R() }}
        spec t {{ R() }} proof t {{
            {goal} by heavy()
            P() by p()
            R() by r()
            close }}"
    );
    let doc = check(&src);
    assert_eq!(doc["checked"], true, "{doc}");
    assert_eq!(last(&doc)["partners"], json!([[1]]));
    // Copying a known large formula after opening P needs no distribution.
    let copy = format!(
        "{decl} predicate P() postulate spec heavy {{ {goal} }}
        spec t {{ P() implies ({goal}) }} proof t {{
            {goal} by heavy()
            assume P()
            {goal} by {goal}
            close }}"
    );
    let copied = check(&copy);
    assert_eq!(copied["checked"], true, "{copied}");
    assert_eq!(last(&copied)["cited"], json!([0]));
    let incomplete = check(&src.replace("P() by p()", ""));
    assert_eq!(incomplete["status"], "open", "{incomplete}");
    assert_eq!(facts(&incomplete).len(), 1);
}
