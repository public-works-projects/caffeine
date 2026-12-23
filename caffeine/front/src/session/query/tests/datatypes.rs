use super::{assertions, close_cases, lower, lower_example, parser};

#[test]
fn seeded_nested_family_keeps_native_ranks_and_reopens_as_source() {
    let source = "data List[A] = Nil | Cons(A, List[A])
data Tree = Node(List[Tree])
constant root: Tree
spec finite() {
    cycle: root = Node(Cons[Tree](root, Nil[Tree]))
    show false
}
proof finite { close }";
    let q = lower_example(source, "finite");
    let list = q.script.find("(declare-datatypes ((List 1))").unwrap();
    let tree = q.script.find("(declare-datatypes ((Tree 0))").unwrap();
    assert!(list < tree);
    assert!(q.script.contains("(par ($caffeine.data.0)"));
    assert!(
        q.script
            .contains("(Node (|$caffeine.field.Node.0| (List Tree)))"),
        "{}",
        q.script
    );
    assert_eq!(
        assertions(&q.script),
        [
            "(assert (= root (Node (Cons root (as Nil (List Tree))))))",
            "(assert (not false))",
        ]
    );
    assert!(
        q.display.contains("data List[A] = Nil | Cons(A, List[A])"),
        "{}",
        q.display
    );
    assert!(q.display.contains("data Tree = Node(List[Tree])"));
    assert!(q.display.contains("Node(Cons[Tree](root, Nil[Tree]))"));
    assert_eq!(
        q.declaration_origins,
        [
            "Datatype of sort List",
            "Datatype of sort Tree",
            "Signature of root"
        ],
    );
    let doc = parser::parse(&q.display).unwrap();
    let copy = close_cases(&doc.decls, "query_goal").unwrap().remove(0);
    assert_eq!(
        assertions(&lower(&doc, &copy.goal, 1500).unwrap().script),
        assertions(&q.script)
    );
}

#[test]
fn generic_function_triggers_specialize_sort_subterms() {
    let source = "data List[A] = Nil | Cons(A, List[A])
function pick[A](List[A]) -> A
predicate Q[A](A)
spec selected[A](xs: List[A]) {
    Q[A](pick[A](xs))
    trigger pick[A](xs)
}
postulate selected
spec target() {
    Q[Int](pick[Int](Nil[Int])) and Q[Bool](pick[Bool](Nil[Bool]))
}
proof target {
    allow selected
    close
}";
    let q = lower_example(source, "target");
    assert!(
        q.script
            .contains("(declare-fun pick ((List $caffeine.type.0)) $caffeine.type.0)")
    );
    assert!(
        q.script.contains(":pattern ((pick xs)) :qid selected"),
        "{}",
        q.script
    );
    assert!(q.script.contains("(pick (as Nil (List Int)))"));
    assert!(q.script.contains("(pick (as Nil (List Bool)))"));
    assert!(q.display.contains("pick[Int](Nil[Int])"));
    assert!(q.display.contains("pick[Bool](Nil[Bool])"));
}

#[test]
fn matched_generic_scrutinee_specializes_the_constructor_in_trigger() {
    let source = "data List[A] = Nil | Cons(A, List[A])
predicate P[A](List[A])
spec matched[A](xs: List[A]) {
    spec h(x: A) {
        P[A](Cons[A](x, xs))
        trigger P[A](Cons[A](x, xs))
    }
    show false
}
proof matched {
    match xs {
        Nil {}
        Cons(x, tail) {}
    }
    close
}";
    let doc = parser::parse(source).unwrap();
    let cases = close_cases(&doc.decls, "matched").unwrap();
    let expected = [
        ("Nil", "(P (Cons x (as Nil (List $caffeine.rigid.0))))"),
        ("Cons", "(P (Cons x_ (Cons x tail)))"),
    ];
    for (name, term) in expected {
        let case = cases
            .iter()
            .find(|case| case.goal.case.as_deref() == Some(name))
            .unwrap();
        let query = lower(&doc, &case.goal, 1500).unwrap();
        assert!(
            query
                .script
                .contains(&format!("(! {term} :pattern ({term})")),
            "{}\n{}",
            name,
            query.script
        );
    }
}

#[test]
fn matched_monomorphic_scrutinee_keeps_shadowed_arm_field_free_in_trigger() {
    let source = "sort Item
data List = Nil | Cons(Item, List)
predicate P(List)
spec matched(xs: List) {
    spec h(x: Item) {
        P(Cons(x, xs))
        trigger P(Cons(x, xs))
    }
    show false
}
proof matched {
    match xs {
        Nil {}
        Cons(x, tail) {}
    }
    close
}";
    let doc = parser::parse(source).unwrap();
    let cases = close_cases(&doc.decls, "matched").unwrap();
    let case = cases
        .iter()
        .find(|case| case.goal.case.as_deref() == Some("Cons"))
        .unwrap();
    let query = lower(&doc, &case.goal, 1500).unwrap();
    let term = "(P (Cons x_ (Cons x tail)))";
    assert!(
        query
            .script
            .contains(&format!("(! {term} :pattern ({term})")),
        "{}",
        query.script
    );
}

#[test]
fn definition_on_a_concrete_list_uses_the_same_constructor_family() {
    let source = "data List[A] = Nil | Cons(A, List[A])
function headOrZero(List[Int]) -> Int
spec headOrZero_Nil() { headOrZero(Nil[Int]) = 0 }
spec headOrZero_Cons(x: Int, xs: List[Int]) { headOrZero(Cons[Int](x, xs)) = x }
defined headOrZero by headOrZero_Nil, headOrZero_Cons
spec target(x: Int, xs: List[Int]) { headOrZero(Cons[Int](x, xs)) = x }
proof target {
    allow headOrZero
    close
}";
    let q = lower_example(source, "target");
    assert!(
        q.script
            .contains("(declare-fun headOrZero ((List Int)) Int)")
    );
    assert!(q.script.contains("(headOrZero (as Nil (List Int)))"));
    assert!(q.script.contains(":pattern ((headOrZero (Cons "));
    assert!(q.display.contains("headOrZero(Cons[Int](x, xs))"));
}
