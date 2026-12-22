use super::*;

#[test]
fn reachable_ranks_include_generated_functions_and_pattern_only_sorts() {
    let x = json!(["var", 0, "A"]);
    let rhs = node("w!0", "A", vec![x.clone()]);
    let raw = json!([[
        "forall", [["x", "A"]], logic("=", vec![x.clone(), rhs]),
        { "qid":"h", "skid":null, "weight":1,
          "patterns":[[node("tag", "OnlyPattern", vec![x])]], "no_patterns":[] }
    ]]);
    let surface = run(raw);
    assert!(surface.contains("sort OnlyPattern\n"));
    assert!(surface.contains("function w!0(A) -> A\n"));
    assert!(surface.contains("function tag(A) -> OnlyPattern\n"));
    let smt = reopen(&surface).unwrap();
    assert_eq!(smt.lines().filter(|l| l.starts_with("(assert ")).count(), 1);
    assert!(smt.contains("(declare-fun w!0 (A) A)"));
    assert!(smt.contains(":pattern ((tag x))"));
    assert!(!smt.contains("(not false)"));
    assert!(!smt.contains("check-sat"));
}

#[test]
fn stock_4_13_3_uninterpreted_kind_supplies_its_rank() {
    let raw = json!([["app", "P", 45102, "Bool", [["app", "x", 45102, "A", []]]]]);
    let text = run(raw);
    assert!(text.starts_with("sort A\npredicate P(A)\nconstant x: A\n"));
}

#[test]
fn reopen_preserves_nested_metadata_and_lexical_shadowing() {
    let x = json!(["var", 0, "A"]);
    let raw = json!([
        pred("P", constant("x")),
        ["forall", [["x", "A"]],
          ["exists", [["x", "A"]], pred("P", x.clone()),
           { "qid":"nested // identity", "skid":"worker", "weight":4,
             "patterns":[], "no_patterns":[pred("P", x.clone())] }],
         { "qid":"root", "skid":null, "weight":1,
           "patterns":[[pred("P", x)]], "no_patterns":[] }]
    ]);
    let surface = run(raw);
    assert!(surface.contains("constant x: A"));
    assert!(surface.contains("exists x: A @qid(\"nested // identity\")"));
    let smt = reopen(&surface).unwrap();
    assert!(smt.contains("(assert (P x))"));
    assert!(smt.contains("(exists ((x A)) (! (P x) :qid |nested // identity| :skolemid worker :weight 4 :no-pattern (P x)))"));
    assert!(smt.contains(":qid root :pattern ((P x))"));
}

#[test]
fn generated_symbols_are_reserved_and_reversible() {
    let raw = json!([
        pred("P", node("generated.$", "A", vec![constant("a")])),
        pred("P", constant("__z3_symbol_67656e6572617465642e24")),
    ]);
    let surface = run(raw);
    let names = aliases(&surface).unwrap();
    assert_eq!(names.len(), 2);
    assert!(
        names
            .iter()
            .any(|mapping| mapping.contains("represents \"generated.$\""))
    );
    let smt = reopen(&surface).unwrap();
    assert!(smt.contains("(declare-fun |generated.$| (A) A)"));
    assert!(smt.contains("(declare-fun __z3_symbol_67656e6572617465642e24 () A)"));
}

#[test]
fn interpreted_multiply_reopens_with_original_association() {
    let n = |number| node(number, "Int", vec![]);
    let mult = node(
        "*",
        "Int",
        vec![n("-1"), node("+", "Int", vec![n("2"), n("3")])],
    );
    let surface = run(json!([logic("<", vec![n("17"), mult])]));
    assert!(surface.contains("17 < -1 * (2 + 3)"));
    assert_eq!(
        reopen(&surface).unwrap(),
        "(assert (< 17 (* -1 (+ 2 3))))\n"
    );
}

#[test]
fn guarded_fact_spellings_no_longer_reopen() {
    for facts in [
        "true if true",
        "if true {\n        true\n        false\n    }",
        "unless false {\n        true\n        false\n    }",
        "spec h(x: Bool) {\n        x if false\n    }",
    ] {
        let snapshot = format!("spec {{\n    {facts}\n    show false\n}}\n");
        assert!(reopen(&snapshot).is_err(), "{snapshot}");
    }
    let conditional = "spec {\n    if true then true else false\n    show false\n}\n";
    assert_eq!(
        reopen(conditional).unwrap(),
        "(assert (ite true true false))\n"
    );
}

#[test]
fn copied_snapshots_require_spec_spelling_for_both_scopes() {
    let source = "spec {\n    spec h(x: Bool) {\n        x\n    }\n    show false\n}\n";
    assert_eq!(
        reopen(source).unwrap(),
        "(assert (forall ((x Bool)) (! x :qid h)))\n"
    );
    assert!(reopen(&source.replacen("spec {", "theorem {", 1)).is_err());
    for retired in ["rule", "axiom"] {
        assert!(reopen(&source.replace("spec h", &format!("{retired} h"))).is_err());
    }
}

#[test]
fn reserved_spellings_remain_reversible_solver_symbols() {
    let raw = json!([logic(
        "and",
        vec![
            node("axiom", "Bool", vec![]),
            node("theorem", "Bool", vec![]),
            node("rule", "Bool", vec![]),
            node("spec", "Bool", vec![]),
            node("match", "Bool", vec![]),
            node("cases", "Bool", vec![]),
        ]
    )]);
    let surface = run(raw);
    assert_eq!(aliases(&surface).unwrap().len(), 6);
    let smt = reopen(&surface).unwrap();
    assert!(smt.contains("(assert (and axiom theorem rule spec |match| cases))"));
}

#[test]
fn harmless_layout_reopens_and_unsafe_edits_are_rejected() {
    let source = "// snapshot\nsort A // type\nconstant a: A\npredicate P(A)\n\
                  spec   {\n    P( // break\n        a\n    )\n    show   false\n} // end\n";
    let smt = reopen(source).unwrap();
    assert!(smt.ends_with("(assert (P a))\n"));
    for bad in [
        source.replace("spec   {", "spec named {"),
        source.replace("show   false", "show false\nclose"),
        source.replace("        a", "        false"),
        source.replace("        a", "        missing"),
        format!("{source}spec {{\nshow false\n}}"),
        "spec {\nforall x: Bool @qid(\"x|) (check-sat)\"). x\nshow false\n}".into(),
        format!(
            "spec {{\n{}true{}\nshow false\n}}",
            "(".repeat(512),
            ")".repeat(512)
        ),
    ] {
        assert!(reopen(&bad).is_err(), "{bad}");
    }
}
