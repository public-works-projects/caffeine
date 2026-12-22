use super::lower_example;

#[test]
fn live_origins_follow_the_rendered_preamble_and_skip_builtins() {
    let source = "data Tree = Leaf(Int) | Node(Forest)
data Forest = Empty | Cons(Tree, Forest)
sort Key
constant root: Tree
predicate Good(Tree, Key)
spec ordered(z: Key, a: Int, p: Tree) {
    Good(if a + 1 > 0 then root else p, z)
}
proof ordered { close }
";
    let q = lower_example(source, "ordered");
    let (declarations, _) = q.display.split_once("\nspec {\n").unwrap();
    assert_eq!(
        declarations.trim_end(),
        "sort Key
data Tree = Leaf(Int) | Node(Forest)
data Forest = Empty | Cons(Tree, Forest)
constant root: Tree
predicate Good(Tree, Key)
constant z: Key
constant a: Int
constant p: Tree"
    );
    assert_eq!(
        q.declaration_origins,
        [
            "Sort Key",
            "Datatype of sort Tree",
            "Datatype of sort Forest",
            "Signature of root",
            "Signature of Good",
            "Local z of sort Key",
            "Local a of sort Int",
            "Local p of sort Tree",
        ]
    );
}

#[test]
fn copied_origins_follow_source_order_even_when_smt_regroups_declarations() {
    let source = "sort Z
sort A
data Tree = Leaf(payload: Z)
constant t: Tree
predicate Check(Tree, A)
constant a: A
constant n: Int

spec {
    spec h(k: A) {
        Check(t, k)
        trigger Check(t, k)
    }
    Check(t, a)
    n < -1
    show false
}
";
    let doc = crate::parser::parse(source).unwrap();
    let name = &doc.decls.last().unwrap().name;
    let q = lower_example(source, name);
    assert_eq!(q.display, source);
    assert!(q.script.contains("(declare-sort A 0)\n(declare-sort Z 0)"));
    assert_eq!(
        q.declaration_origins,
        [
            "Copied declaration · Sort Z",
            "Copied declaration · Sort A",
            "Copied declaration · Datatype of sort Tree",
            "Copied declaration · Signature of t",
            "Copied declaration · Signature of Check",
            "Copied declaration · Signature of a",
            "Copied declaration · Signature of n",
        ]
    );
    assert_eq!(
        q.origins,
        [
            "Copied assertion 1",
            "Copied assertion 2",
            "Copied assertion 3"
        ]
    );
}
