#![forbid(unsafe_code)]

use caffeine_steps::check_source;
use serde_json::Value;

const DECLARATIONS: &str = r#"predicate P
predicate Q
predicate R
predicate S
predicate T
postulate spec pr { P implies R }
postulate spec pq { P implies Q }
postulate spec qr { Q implies R }
postulate spec lic { P implies T }
postulate spec rs { R implies S }
postulate spec rp { R implies P }
postulate spec np { not P implies R }
postulate spec p { P }
postulate spec nr { not R }"#;

const CONDITIONALS: [(&str, &str); 3] = [
    ("row", "P implies R by pr"),
    ("flat hypothesis", "assume P\n    Q by pq\n    R by qr"),
    (
        "closed arm",
        "if P {\n        Q by pq\n        R by qr\n    }",
    ),
];

fn report(source: &str) -> Value {
    let offset = source.rfind("close").unwrap();
    serde_json::from_str(&check_source(source, offset)).unwrap()
}

fn check(source: &str, status: &str) -> Value {
    let result = report(source);
    assert_eq!(result["status"], status, "{source}\n{result}");
    result
}

fn rows(result: &Value) -> &[Value] {
    result["scope"]["tree"]["facts"].as_array().unwrap()
}

fn document(decls: &str, goal: &str, proof: &str) -> String {
    format!("{decls}\nspec trial {{ {goal} }}\nproof trial {{\n{proof}\n    close\n}}")
}

// Each entry supplies the goal, any additional prefix, and a written use.
// The single differing source in the three columns is the conditional.
const MATRIX: [(&str, &str, &str, &str); 15] = [
    ("goal", "P implies R", "", ""),
    ("nested goal", "S implies (P implies R)", "", ""),
    ("iff goal", "P iff R", "R implies P by rp", ""),
    (
        "iff line",
        "P iff R",
        "R implies P by rp",
        "P iff R by R implies P",
    ),
    ("modus ponens", "R", "P by p", "R by P"),
    ("cited modus ponens", "R", "P by p", "R by P implies R"),
    (
        "chain by second link",
        "P implies S",
        "R implies S by rs",
        "P implies S by R implies S",
    ),
    (
        "chain by first link",
        "P implies S",
        "R implies S by rs",
        "P implies S by P implies R",
    ),
    ("modus tollens", "not P", "not R by nr", "not P by not R"),
    (
        "cited modus tollens",
        "not P",
        "not R by nr",
        "not P by P implies R",
    ),
    ("cover", "R", "not P implies R by np", "R by lem(P)"),
    (
        "contrapositive",
        "not R implies not P",
        "",
        "not R implies not P by P implies R",
    ),
    (
        "restatement",
        "P implies R",
        "",
        "P implies R by P implies R",
    ),
    (
        "weakening",
        "P implies (R or S)",
        "",
        "P implies (R or S) by P implies R",
    ),
    (
        "unpack",
        "P iff R",
        "R implies P by rp",
        "P iff R by P implies R\n    unpack P iff R",
    ),
];

fn matrix_source(goal: &str, prelude: &str, conditional: &str, use_line: &str) -> String {
    let proof = ["P implies T by lic", prelude, conditional, use_line]
        .into_iter()
        .filter(|line| !line.is_empty())
        .collect::<Vec<_>>()
        .join("\n    ");
    document(DECLARATIONS, goal, &format!("    {proof}"))
}

#[test]
fn written_flat_and_block_conditionals_check_the_same_fifteen_uses() {
    let mut differences = Vec::new();
    for (name, goal, prelude, use_line) in MATRIX {
        let actual: Vec<_> = CONDITIONALS
            .iter()
            .map(|(form, conditional)| {
                let source = matrix_source(goal, prelude, conditional, use_line);
                let result = report(&source);
                if name == "modus tollens" || name.starts_with("chain by") {
                    let row = rows(&result)
                        .iter()
                        .find(|row| row["formula"] == goal)
                        .unwrap();
                    assert_eq!(row["scope"], 0, "{source}\n{result}");
                    assert_eq!(row["reason"], use_line.split_once(" by ").unwrap().1);
                }
                (*form, result["status"].clone(), result["error"].clone())
            })
            .collect();
        // The flat mp example places Q and R at the root because P was
        // already there. No independent child R exists for this citation.
        if name == "modus ponens" {
            assert_eq!(actual[0].1, "checked");
            assert_eq!(actual[2].1, "checked");
            assert_eq!(actual[1].1, "open");
            assert!(
                actual[1].2["message"]
                    .as_str()
                    .unwrap()
                    .contains("R is already in scope")
            );
        } else if actual.iter().any(|(_, status, _)| status != "checked") {
            differences.push((name, actual));
        }
    }
    assert!(
        differences.is_empty(),
        "conditional matrix differences: {differences:#?}"
    );
}

#[test]
fn an_exported_conditional_does_not_validate_bad_syntax_or_missing_evidence() {
    for (_, conditional) in CONDITIONALS {
        for (goal, prelude, use_line, status) in [
            ("(P implies R) and S or P implies R", "", "", "unsupported"),
            ("(P implies R) and T", "T by T1", "", "invalid"),
            ("R", "", "", "open"),
            ("R", "", "R by P implies R", "open"),
        ] {
            check(&matrix_source(goal, prelude, conditional, use_line), status);
        }
    }
}

#[test]
fn two_nested_arms_keep_the_outer_condition() {
    let declarations = format!(
        "{DECLARATIONS}
postulate spec nestedRule {{ S implies (P implies R) }}
postulate spec nestedLicence {{ S implies (P implies T) }}"
    );
    let arms = [
        "    S implies (P implies R) by nestedRule",
        "    S implies (P implies T) by nestedLicence\n    assume S\n    assume P\n    Q by pq\n    R by qr",
        "    if S {\n        if P {\n            Q by pq\n            R by qr\n        }\n    }",
    ];
    for proof in arms {
        check(
            &document(&declarations, "S implies (P implies R)", proof),
            "checked",
        );
    }

    let guarded = format!("{DECLARATIONS}\npostulate spec inside {{ (S and P) implies R }}");
    let proof = "    if S {\n        if P { R by inside }\n    }";
    check(
        &document(&guarded, "S implies (P implies R)", proof),
        "checked",
    );
    check(&document(&guarded, "P implies R", proof), "open");
}

#[test]
fn signed_opening_of_an_iff_can_support_a_closed_conditional() {
    let declarations = r#"predicate P
predicate R
predicate S
postulate spec link { P iff R }
postulate spec finish { not R implies S }
postulate spec signed { not P implies S }"#;
    let tails = [
        "not P implies S by signed",
        "assume not P\n    S by finish",
        "if not P { S by finish }",
    ];
    for tail in tails {
        let proof = format!("    P iff R by link\n    {tail}");
        let result = check(
            &document(declarations, "not P implies S", &proof),
            "checked",
        );
        assert!(
            rows(&result)
                .iter()
                .all(|f| f["reason_kind"] != "iff_direction"),
            "{result}"
        );
    }
    let weakened = declarations.replace("P iff R", "P implies R");
    let proof = "    P implies R by link\n    if not P { S by finish }";
    check(&document(&weakened, "not P implies S", proof), "open");
}

#[test]
fn ordered_arms_export_the_whole_path_including_earlier_failed_tests() {
    let declarations = "predicate A\npredicate B\npredicate F";
    for (path, partial, arm) in [
        ("not A and B", "B", "B { F by rule } else {}"),
        ("not A and not B", "not B", "B {} else { F by rule }"),
    ] {
        let declarations = format!("{declarations}\npostulate spec rule {{ ({path}) implies F }}");
        let goal = format!("({path}) implies F");
        let cases = format!("    cases {{ A {{}} {arm} }}");
        for proof in [
            format!("    ({path}) implies F by rule"),
            format!("    assume {path}\n    F by rule"),
            cases.clone(),
        ] {
            check(&document(&declarations, &goal, &proof), "checked");
        }
        let wrong_goal = format!("{partial} implies F");
        let result = check(&document(&declarations, &wrong_goal, &cases), "open");
        let arm = if partial == "B" { 2 } else { 3 };
        assert_eq!(result["scope"]["tree"]["scopes"][arm]["supposition"], path);
    }
}

#[test]
fn empty_local_support_licenses_a_conditional_without_leaking_its_conclusion() {
    let declarations = r#"predicate P
predicate R
predicate T
postulate spec seed { R }
postulate spec conditional { P implies R }
postulate spec licence { P implies T }"#;
    let arms = [
        "    P implies R by conditional",
        "    P implies T by licence\n    assume P\n    R by seed",
        "    if P { R by seed }",
    ];
    for proof in arms {
        check(&document(declarations, "P implies R", proof), "checked");
    }

    let block = arms[2];
    let good = document(declarations, "P implies R", block);
    let result = check(&good, "checked");
    let root = &result["scope"]["tree"]["root"];
    assert!(
        rows(&result).iter().all(|row| {
            row["scope"] != *root || (row["formula"] != "R" && row["formula"] != "P implies R")
        }),
        "{result}"
    );
    let r = rows(&result)
        .iter()
        .find(|row| row["formula"] == "R")
        .unwrap();
    assert_eq!(r["support"], serde_json::json!([]), "{r}");
    check(&document(declarations, "R", block), "open");
}

#[test]
fn a_closed_conditional_licenses_a_later_flat_opening() {
    for prior in ["P implies R by pr", "if P { R by pr }"] {
        let proof = format!("    {prior}\n    assume P");
        let source = document(DECLARATIONS, "S", &proof);
        let result = check(&source, "open");
        assert_eq!(
            result["error"]["span"]["start"],
            source.rfind("close").unwrap(),
            "{result}"
        );
        let tree = &result["scope"]["tree"];
        let lexical_arms: Vec<_> = tree["scopes"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|scope| scope["kind"] == "arm")
            .map(|scope| &scope["id"])
            .collect();
        assert!(
            rows(&result).iter().any(|row| {
                row["formula"] == "R"
                    && row["scope"] != tree["root"]
                    && !lexical_arms.contains(&&row["scope"])
            }),
            "{result}"
        );
    }
    check(&document(DECLARATIONS, "S", "    assume P"), "invalid");
}

#[test]
fn a_conjunction_proof_meets_the_goal_before_and_after_its_brace() {
    let src = document(
        DECLARATIONS,
        "P implies (P and Q)",
        "    if P { P and Q by pq }",
    );
    let brace = src.find("}\n    close").unwrap();
    let before: Value = serde_json::from_str(&check_source(&src, brace)).unwrap();
    let after: Value = serde_json::from_str(&check_source(&src, brace + 1)).unwrap();
    assert_eq!(after["status"], "checked");
    // The row in the open arm already shows the goal by its guard.
    assert_eq!(before["scope"]["tree"]["goals"][0]["met"], true);
    let goal = &after["scope"]["tree"]["goals"][0];
    assert_eq!(goal["met"], true);
    assert_eq!(goal["witnesses"], serde_json::json!([1, 0]));
    assert_eq!(goal["conditional_inputs"][0]["span"]["start"], brace);
    assert_eq!(rows(&before), rows(&after));
    assert_eq!(rows(&after).len(), 4);
    assert_eq!(rows(&after)[1]["formula"], "P and Q");
}

#[test]
fn repeated_equal_arms_do_not_multiply_openings() {
    let proof = "    if P { R by pr }\n".repeat(128);
    let result = check(&document(DECLARATIONS, "P implies R", &proof), "checked");
    assert_eq!(rows(&result).len(), 128 * 3 - 1);
    for (id, row) in rows(&result).iter().enumerate() {
        assert_eq!(row["id"], id);
        for source in row["sources"].as_array().unwrap() {
            assert!(source.as_u64().unwrap() < id as u64);
        }
    }
}

#[test]
fn projecting_a_large_opened_conjunction_shares_its_condition() {
    let src = r#"predicate A()
predicate B()
predicate C()
predicate D()
predicate E()
postulate spec r0() { (((E() iff A()) iff (not E() and C())) iff (C() or not ((B() iff E())))) implies (not (((A() and (not A() and B())) or ((A() iff not D()) or (E() or E())))) and D()) }
spec t { (((E() iff A()) iff (not E() and C())) iff (C() or not ((B() iff E())))) implies D() }
proof t {
  (((E() iff A()) iff (not E() and C())) iff (C() or not ((B() iff E())))) implies (not (((A() and (not A() and B())) or ((A() iff not D()) or (E() or E())))) and D()) by r0()
  assume ((E() iff A()) iff (not E() and C())) iff (C() or not ((B() iff E())))
  D() by (((E() iff A()) iff (not E() and C())) iff (C() or not ((B() iff E())))) implies (not (((A() and (not A() and B())) or ((A() iff not D()) or (E() or E())))) and D())
  close
}
"#;
    check(src, "checked");
}

#[test]
fn a_derivable_but_absent_clause_is_not_a_local_citation() {
    let proof = "    P by p\n    P implies Q by pq\n    Q implies R by qr\n    R by Q";
    let doc = check(&document(DECLARATIONS, "R", proof), "open");
    assert_eq!(doc["error"]["message"], "Still need Q before using it");
    let explicit = proof.replace("R by Q", "Q by P\n    R by Q");
    check(&document(DECLARATIONS, "R", &explicit), "checked");
}
