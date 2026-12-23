//! R-SORT-01/02. Independent replay of regular lists and concrete nesting.
#![forbid(unsafe_code)]

use caffeine_front::{parser::parse, service::termination_source};
use caffeine_kernel::termination::Relation;
use caffeine_kernel::{CheckFailure, Report, check, check_detailed, close_cases, termination_rows};
use serde_json::{Value, json};

const ROSE: &str = include_str!("../../examples/rose.caf");
const LIST: &str = "data List[A] = Nil | Cons(A, List[A])";

fn accepted(source: &str) -> Vec<Report> {
    let doc = parse(source).unwrap_or_else(|error| panic!("{source}\n{error:?}"));
    check(&doc.decls, None).unwrap_or_else(|error| panic!("{source}\n{error:?}"))
}

fn rejected(source: &str) {
    if let Ok(doc) = parse(source) {
        assert!(
            matches!(
                check_detailed(&doc.decls, None),
                Err(CheckFailure::Rejected(_))
            ),
            "expected a rejection:\n{source}"
        );
    }
}

#[test]
fn rose_copy_replays_by_all_three_immediate_recursive_edges() {
    let reports = accepted(ROSE);
    assert_eq!(reports.len(), 2);
    assert!(reports.iter().all(|report| report.axioms.is_empty()));
    let doc = parse(ROSE).unwrap();
    let rows = termination_rows(&doc.decls, "treeIdentity").unwrap();
    assert!(rows.iter().all(|r| r.relations == [[Relation::Smaller]]));
    let mut edges = rows
        .iter()
        .map(|r| (r.caller.as_str(), r.callee.as_str(), r.case.as_deref()))
        .collect::<Vec<_>>();
    edges.sort_unstable();
    assert_eq!(
        edges,
        [
            ("forestIdentity", "forestIdentity", Some("Cons")),
            ("forestIdentity", "treeIdentity", Some("Cons")),
            ("treeIdentity", "forestIdentity", Some("Node")),
        ]
    );
    let cases = close_cases(&doc.decls, "forestIdentity").unwrap();
    assert!(cases.iter().any(|case| {
        case.goal.case.as_deref() == Some("Cons")
            && case
                .goal
                .instances
                .iter()
                .any(|(_, name, _)| name == "copyForest_Cons")
    }));
}

#[test]
fn a_rebuilt_list_is_not_a_decreasing_argument() {
    let source = ROSE.replace(
        "use forestIdentity(r)",
        "use forestIdentity(Cons[Tree](t, r))",
    );
    let doc = parse(&source).unwrap();
    let rows = termination_rows(&doc.decls, "treeIdentity").unwrap();
    let rebuilt = rows
        .iter()
        .find(|r| r.caller == "forestIdentity" && r.callee == "forestIdentity")
        .unwrap();
    assert_eq!(rebuilt.relations, [[Relation::Same]]);
    let failure = check_detailed(&doc.decls, None).unwrap_err();
    assert!(
        failure.error().message.contains("does not decrease"),
        "{failure:?}"
    );
}

#[test]
fn generic_list_induction_replays_at_distinct_rigid_and_builtin_sorts() {
    let source = format!(
        "{LIST}
spec acyclic[A](x: A, xs: List[A]) {{ not (xs = Cons[A](x, xs)) }}
proof acyclic {{
    induction xs {{
        Nil {{ }}
        Cons(h, t) with ih {{ use ih }}
    }}
    close
}}
spec again[B](x: B, xs: List[B]) {{ not (xs = Cons[B](x, xs)) }}
proof again {{
    use acyclic[B](x, xs)
    close
}}
spec both(n: Int, b: Bool) {{
    show not (Nil[Int] = Cons[Int](n, Nil[Int]))
         and not (Nil[Bool] = Cons[Bool](b, Nil[Bool]))
}}
proof both {{
    use acyclic[Int](n, Nil[Int])
    use acyclic[Bool](b, Nil[Bool])
    close
}}"
    );
    let reports = accepted(&source);
    assert_eq!(reports.len(), 3);
    assert!(reports.iter().all(|report| report.axioms.is_empty()));
    rejected(&source.replace("use acyclic[B]", "use acyclic[Int]"));
    rejected(&source.replace("Cons(h, t) with ih", "Cons[A](h, t) with ih"));
}

#[test]
fn termination_search_proposes_a_measure_for_a_generic_list_parameter() {
    let source = format!(
        "{LIST}
spec visit[A](xs: List[A]) {{ xs = xs }}
proof visit {{
    match xs {{
        Nil {{ }}
        Cons(h, t) {{ use visit[A](t) }}
    }}
    close
}}"
    );
    let doc = parse(&source).unwrap();
    assert!(check(&doc.decls, None).is_err(), "{source}");
    let result: Value = serde_json::from_str(&termination_source(&source)).unwrap();
    let group = &result["groups"][0];
    assert_eq!(group["checked"], false, "{result}");
    assert_eq!(
        group["proposal"],
        json!({"visit":"decreases xs"}),
        "{result}"
    );
    assert_eq!(result["edited_checked"], true, "{result}");
    let edited = result["edited"].as_str().unwrap();
    assert!(edited.contains("    decreases xs\n    match xs"));
    let reports = accepted(edited);
    assert_eq!(reports[0].name, "visit");
    assert!(reports[0].axioms.is_empty());
}

#[test]
fn applied_constructor_ranks_preserve_tuple_order_and_arity() {
    let source = "data Pair[A, B] = MkPair(A, B)
spec ordered(n: Int, b: Bool) {
    show MkPair[Int,Bool](n, b) = MkPair[Int,Bool](n, b)
}
proof ordered { close }";
    accepted(source);
    for wrong in [
        "MkPair[Bool,Int](b, n)",
        "MkPair[Int](n, b)",
        "MkPair[Int,Bool,Int](n, b)",
        "MkPair(n, b)",
    ] {
        let changed = source.replace("= MkPair[Int,Bool](n, b)", &format!("= {wrong}"));
        rejected(&changed);
    }
}

#[test]
fn nil_supplies_a_tree_without_leaf_and_cross_sort_cycles_are_refuted() {
    let source = format!(
        "{LIST}
data Tree = Node(List[Tree])
spec seed {{ Node(Nil[Tree]) = Node(Nil[Tree]) }}
proof seed {{ close }}
spec noCycle(t: Tree) {{ not (t = Node(Cons[Tree](t, Nil[Tree]))) }}
proof noCycle {{ close }}"
    );
    accepted(&source);
    let changed = source.replace(
        "not (t = Node(Cons[Tree](t, Nil[Tree])))",
        "not (t = Node(Nil[Tree]))",
    );
    let doc = parse(&changed).unwrap();
    assert!(matches!(
        check_detailed(&doc.decls, None),
        Err(CheckFailure::Open(_))
    ));
}

#[test]
fn an_old_box_head_cannot_seed_a_new_cycle_but_leaf_can() {
    let source = "data Box[A] = Pack(A)
data Tree = Leaf | Node(Box[Tree])
spec seed { Node(Pack[Tree](Leaf)) = Node(Pack[Tree](Leaf)) }
proof seed { close }";
    accepted(source);
    let missing = "data Box[A] = Pack(A)
data Tree = Node(Box[Tree])
spec seed { true }
proof seed { close }";
    let doc = parse(missing).unwrap();
    assert!(matches!(
        check_detailed(&doc.decls, None),
        Err(CheckFailure::Rejected(_))
    ));
    assert!(close_cases(&doc.decls, "seed").is_err());
}

#[test]
fn a_nullary_seed_does_not_admit_nonuniform_recursion() {
    let source = "data Bush[A] = Empty | Branch(Bush[Bush[A]])
spec seed { Empty[Int] = Empty[Int] }
proof seed { close }";
    rejected(source);
}
