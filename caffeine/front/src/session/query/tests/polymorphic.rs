use super::{DeclKind, Expr, Obligation, assertions, close_cases, lower, parser};
use crate::parser::Document;

const FIXTURE: &str = "sort Element
function make(Int) -> Element
constant seed: Element
predicate P(Element)
spec offered(x: Int) {
    P(make(x))
    trigger make(x)
}
postulate offered
spec target(e: Element) {
    known: P(seed)
    show P(make(4))
}
proof target {
    allow offered
    close
}";

fn specialize(expr: &mut Expr, actual: &str) {
    match expr {
        Expr::Name(name) if name == "seed" => *name = format!("{name}[{actual}]"),
        Expr::App(name, args) => {
            if matches!(name.as_str(), "P" | "make") {
                *name = format!("{name}[{actual}]");
            }
            for arg in args {
                specialize(arg, actual);
            }
        }
        Expr::Forall(_, body) => specialize(body, actual),
        _ => (),
    }
}

fn fixture(rigid: bool) -> (Document, Obligation) {
    let mut doc = parser::parse(FIXTURE).unwrap();
    let mut goal = close_cases(&doc.decls, "target").unwrap().remove(0).goal;
    for decl in &mut doc.decls {
        if matches!(decl.name.as_str(), "make" | "seed" | "P" | "offered")
            || rigid && decl.name == "target"
        {
            decl.sort_params.push("Element".into());
        }
    }
    specialize(goal.globals.get_mut("offered").unwrap(), "Element");
    for pattern in doc
        .triggers
        .get_mut("offered")
        .unwrap()
        .iter_mut()
        .flatten()
    {
        specialize(pattern, "Element");
    }
    if rigid {
        specialize(&mut goal.goal, "Element");
        specialize(goal.hypotheses.get_mut("known").unwrap(), "Element");
        // Element in the checked goal stands for the theorem's rigid sort.
        doc.decls.retain(|decl| decl.name != "Element");
    } else {
        specialize(&mut goal.goal, "Int");
        specialize(goal.hypotheses.get_mut("known").unwrap(), "Bool");
        goal.locals.clear();
    }
    (doc, goal)
}

#[test]
fn rigid_proof_sorts_and_offered_formals_are_distinct() {
    let (doc, goal) = fixture(true);
    let q = lower(&doc, &goal, 1500).unwrap();
    assert!(q.script.contains("(declare-sort $caffeine.rigid.0 0)"));
    assert_eq!(q.script.matches("(declare-type-var ").count(), 4);
    let assertions = assertions(&q.script);
    assert_eq!(assertions.len(), 3);
    assert!(assertions[0].contains("((as make $caffeine.type.3) x)"));
    assert!(assertions[0].contains(":pattern (((as make $caffeine.type.3) x))"));
    assert_eq!(assertions[1], "(assert (P (as seed $caffeine.rigid.0)))");
    assert_eq!(
        assertions[2],
        "(assert (not (P ((as make $caffeine.rigid.0) 4))))"
    );
    let expected = [
        "sort Element",
        "function make[Element_](Int) -> Element_",
        "constant seed[Element_]: Element_",
        "predicate P[Element_](Element_)",
        "constant e: Element",
        "spec offered[Element_]() {",
        "P[Element_](make[Element_](x))",
        "postulate offered",
        "P[Element](seed[Element])",
        "proof query_goal {\n    allow offered",
    ];
    for text in expected {
        assert!(q.display.contains(text), "missing {text:?}\n{}", q.display);
    }
    assert_eq!(q.declaration_origins.len(), 5);
    assert_eq!(q.origins.len(), assertions.len());
}

#[test]
fn ground_actuals_keep_result_only_applications_distinct() {
    let (doc, goal) = fixture(false);
    let q = lower(&doc, &goal, 1500).unwrap();
    assert!(!q.script.contains("(declare-sort Element "));
    assert!(q.script.contains("(assert (P (as seed Bool)))"));
    assert!(q.script.contains("(assert (not (P ((as make Int) 4))))"));
    assert!(q.display.contains("P[Bool](seed[Bool])"));
    assert!(q.display.contains("P[Int](make[Int](4))"));
}

#[test]
fn rejects_missing_substitution_and_phantom_native_rank() {
    let (mut doc, mut goal) = fixture(false);
    let name = "P";
    let Expr::App(head, _) = &mut goal.goal else {
        panic!("expected application")
    };
    *head = name.into();
    assert!(
        lower(&doc, &goal, 1500)
            .err()
            .unwrap()
            .contains("Missing explicit sort arguments")
    );
    specialize(&mut goal.goal, "Int");
    let make = doc
        .decls
        .iter_mut()
        .find(|decl| decl.name == "make")
        .unwrap();
    assert!(matches!(make.kind, DeclKind::Function(..)));
    make.sort_params.push("Phantom".into());
    assert!(
        lower(&doc, &goal, 1500)
            .err()
            .unwrap()
            .contains("'Phantom' does not occur")
    );
}

#[test]
fn authored_query_reopens_without_capturing_v0() {
    let source = "function make[v0](Int) -> v0
constant seed[v0]: v0
predicate P[v0](v0)
spec offered[v0](x: Int) {
    P[v0](make[v0](x))
    trigger make[v0](x)
}
postulate offered
spec another[U](v0: Int) {
    P[U](make[U](v0))
}
postulate another
spec target[v0](x: Int) {
    known: P[v0](seed[v0])
    show P[v0](make[v0](x))
}
proof target {
    allow offered
    allow another
    close
}";
    let q = super::lower_example(source, "target");
    assert!(q.display.contains("spec offered[v0_]() {"), "{}", q.display);
    assert!(q.display.contains("forall v0_: Int"), "{}", q.display);
    assert!(q.display.contains("allow offered\n    allow another"));
    assert_eq!(q.script.matches("(declare-type-var ").count(), 5);
    assert!(
        q.script
            .contains(":pattern (((as make $caffeine.type.3) x_))")
    );
    let doc = parser::parse(&q.display).unwrap();
    let replay = close_cases(&doc.decls, "query_goal").unwrap();
    assert!(replay[0].open.is_some());
    let copied = lower(&doc, &replay[0].goal, 1500).unwrap();
    assert_eq!(
        assertions(&copied.script).len(),
        assertions(&q.script).len()
    );
    assert!(copied.script.contains("(as seed v0)"));
}

#[test]
fn repeated_offer_keeps_one_declaration_and_one_sort_substitution() {
    let src = include_str!("../../../../../examples/polymorphic.caf")
        .replace("    use id[Int](n)", "    allow id");
    let q = super::lower_example(&src, "integer");
    assert_eq!(q.display.matches("postulate id").count(), 1);
    assert_eq!(q.script.matches(":qid id").count(), 1);
    assert_eq!(q.origins.len(), 2);
    let copy = parser::parse(&q.display).unwrap();
    assert!(close_cases(&copy.decls, "query_goal").is_ok());
}

#[test]
fn an_opaque_rigid_named_like_a_builtin_stays_opaque_on_copy() {
    let src = "predicate P[A](A)
spec demo[RoundingMode](RoundingMode_: RoundingMode) {
    h: forall t: RoundingMode. P[RoundingMode](t)
    show P[RoundingMode](RoundingMode_)
}
proof demo { close }";
    let q = super::lower_example(src, "demo");
    assert!(q.display.contains("sort RoundingMode__\n"), "{}", q.display);
    assert!(q.display.contains("constant RoundingMode_: RoundingMode__"));
    assert!(q.display.contains("forall t: RoundingMode__."));
    let copy = super::lower_example(&q.display, "query_goal");
    assert!(copy.script.contains("(declare-sort RoundingMode__ 0)"));
    assert!(
        copy.script
            .contains("(declare-fun RoundingMode_ () RoundingMode__)")
    );
}

#[test]
fn named_query_reentry_preserves_postulate_spelling() {
    let long = include_str!("../../../../../examples/polymorphic.caf");
    let short = long
        .replace("spec id[A]", "postulate spec id[A]")
        .replace("\npostulate id", "");
    let separate = super::lower_example(long, "integer");
    let inline = super::lower_example(&short, "integer");
    assert_eq!(inline.script, separate.script);
    for (query, expected) in [(inline, true), (separate, false)] {
        assert_eq!(query.display.contains("postulate spec id["), expected);
        assert_eq!(query.display.contains("\npostulate id\n"), !expected);
        let reopened = parser::parse(&query.display).unwrap();
        assert_eq!(reopened.inline_postulates.contains("id"), expected);
        let copy = super::lower_example(&query.display, "query_goal");
        assert_eq!(copy.display.contains("postulate spec id["), expected);
    }
}
