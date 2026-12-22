use super::*;

#[test]
fn var_ref_trace_proposes_constructor_calls_and_keeps_directional_use() {
    let source = include_str!("../../../../../examples/evalAgree.open.caf");
    let doc = parser::parse(source).unwrap();
    let goal = close_cases(&doc.decls, "evalAgree").unwrap().remove(0).goal;
    let slot = &doc.slots[0];
    let query = crate::session::query::lower(&doc, &goal, 1000).unwrap();
    let events = [
        "requested (eval_VarRef v s)",
        "requested (eval_VarRef v t)",
        "requested (agree_forward (VarRef v) s t)",
        "requested (agree_forward v)",
        "requested (free_VarRef v v)",
    ]
    .map(str::to_owned);
    let search = propose(
        source,
        &doc,
        slot,
        &goal,
        &events,
        &query.order,
        &query.allowed,
    );
    assert_eq!(
        search
            .proposal
            .unwrap()
            .lines
            .into_iter()
            .collect::<BTreeSet<_>>(),
        [
            "use eval(VarRef(v), s)",
            "use eval(VarRef(v), t)",
            "use agree_forward(VarRef(v), s, t, v)",
            "use free(v, VarRef(v))",
        ]
        .map(str::to_owned)
        .into()
    );
    assert_eq!(search.unused_allows.unwrap(), []);
}

#[test]
fn constructor_fields_rejoin_at_the_admitted_argument_position() {
    let source = "sort A
data Tree = Leaf(A, A) | Empty
function f(A, A) -> A
def eval(x: A, t: Tree, y: A) -> A {
    eval(x, Leaf(v, w), y) = f(v, w)
    eval(x, Empty, y) = x
}
spec demo(a: A, b: A, c: A, d: A) { eval(a, Leaf(b, c), d) = f(b, c) }
proof demo { close }";
    let search = solve(
        source,
        &["eval"],
        &[("eval", &["eval_Leaf", "eval_Empty"])],
        &["requested (eval_Leaf a b c d)"],
        Order::new(),
    );
    assert_eq!(
        search.proposal.unwrap().lines,
        ["use eval(a, Leaf(b, c), d)"]
    );
    assert_eq!(search.unused_allows.unwrap(), []);
}

#[test]
fn explicit_defining_specs_use_the_same_canonical_application() {
    let source = "sort A
data Tree = Leaf(A) | Empty
function eval(A, Tree) -> A
spec eval_Leaf(x: A, v: A) { eval(x, Leaf(v)) = v }
spec eval_Empty(x: A) { eval(x, Empty) = x }
defined eval by eval_Leaf, eval_Empty
spec demo(a: A) { eval(a, Empty) = a }
proof demo { close }";
    let search = solve(
        source,
        &["eval_Empty"],
        &[("eval_Empty", &["eval_Empty"])],
        &["requested (eval_Empty a)"],
        Order::new(),
    );
    assert_eq!(search.proposal.unwrap().lines, ["use eval(a, Empty)"]);
    assert_eq!(search.unused_allows.unwrap(), []);
}

#[test]
fn nullary_definitions_need_no_events() {
    let source = "sort A
constant a: A
def base() -> A { base = a }
spec demo() { base = a }
proof demo { close }";
    let search = solve(
        source,
        &["base"],
        &[("base", &["base_eq"])],
        &[],
        Order::new(),
    );
    assert_eq!(search.proposal.unwrap().lines, ["use base"]);
    assert_eq!(search.unused_allows.unwrap(), []);
}

#[test]
fn an_unrelated_equation_spec_keeps_its_declared_label() {
    let source = "sort A
data Tree = Leaf(A)
function eval(Tree) -> A
spec eval_Leaf(v: A) { eval(Leaf(v)) = v }
postulate eval_Leaf
spec demo(a: A) { eval(Leaf(a)) = a }
proof demo { close }";
    let search = solve(
        source,
        &["eval_Leaf"],
        &[("eval_Leaf", &["eval_Leaf"])],
        &["requested (eval_Leaf a)"],
        Order::new(),
    );
    assert_eq!(search.proposal.unwrap().lines, ["use eval_Leaf(a)"]);
}
