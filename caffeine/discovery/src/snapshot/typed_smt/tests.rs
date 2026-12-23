use super::*;
use serde_json::json;

fn app(name: &str, kind: u64, sort: Value, args: Vec<Value>) -> Value {
    json!(["app", name, kind, sort, args])
}

fn fun(name: &str, sort: Value, args: Vec<Value>) -> Value {
    app(name, 49167, sort, args)
}

fn var(name: &str) -> Value {
    json!({"var": name})
}

fn forall(binders: Value, body: Value, patterns: Value) -> Value {
    json!(["forall",binders,body,{"qid":"rule","skid":null,"patterns":patterns,"no_patterns":[],"weight":1}])
}

#[test]
fn rank_only_sort_choices_are_not_merged() {
    let box_of = |arg: Value| json!({"sort":"Box","args":[arg]});
    let fact = |sort| fun("p", json!("Bool"), vec![fun("seed", box_of(sort), vec![])]);
    let raw = json!([
        fact(json!("U")),
        app("not",265,json!("Bool"),vec![fact(json!("V"))]),
        {"datatypes":[],"schemes":[["p",[box_of(var("A"))],"Bool"],["seed",[],box_of(var("A"))]]}
    ]);
    let script = replay(&raw.to_string()).unwrap();
    assert!(script.contains("(declare-sort Box 1)"));
    assert!(script.contains("(declare-type-var A)"));
    assert!(script.contains("(declare-fun p ((Box A)) Bool)"));
    assert_eq!(script.matches("(declare-fun seed ").count(), 1);
    assert!(
        script.ends_with("(assert (p (as seed (Box U))))\n(assert (not (p (as seed (Box V)))))\n")
    );
}

#[test]
fn datatype_formals_remain_local_and_nullary_constructors_are_ascribed() {
    let lst = |item: Value| json!({"datatype":"Lst","args":[item]});
    let nil = |item: Value| app("nil", 2048, lst(item), vec![]);
    let len = |item: Value| fun("len", json!("Int"), vec![nil(item)]);
    let same = |item: Value| {
        app(
            "=",
            258,
            json!("Bool"),
            vec![len(item), app("0", 512, json!("Int"), vec![])],
        )
    };
    let raw = json!([
        same(json!("Int")),same(json!("Bool")),
        {"datatypes":[["Lst",[["nil",[]],["cons",[["head",var("T0")],["tail",lst(var("T0"))]]]],["T0"]]],
         "schemes":[["len",[lst(var("A"))],"Int"]]}
    ]);
    let script = replay(&raw.to_string()).unwrap();
    assert!(script.contains(
        "(declare-datatypes ((Lst 1)) ((par (T0) ((nil) (cons (head T0) (tail (Lst T0)))))))"
    ));
    assert!(!script.contains("(declare-type-var T0)"));
    assert!(script.contains("(= (len (as nil (Lst Int))) 0)"));
    assert!(script.contains("(= (len (as nil (Lst Bool))) 0)"));
}

#[test]
fn nested_tree_replays_with_the_list_family_committed_first() {
    let tree = json!({"datatype":"Tree"});
    let list = |item: Value| json!({"datatype":"ZList","args":[item]});
    let nil = app("Nil", 2048, list(tree.clone()), vec![]);
    let t = fun("t", tree.clone(), vec![]);
    let cons = app("Cons", 2048, list(tree.clone()), vec![t.clone(), nil]);
    let node = app("Node", 2048, tree.clone(), vec![cons]);
    let raw = json!([
        app("=", 258, json!("Bool"), vec![t, node]),
        {"datatypes":[
            ["Tree",[["Node",[["kids",list(tree)]]]],[]],
            ["ZList",[["Nil",[]],["Cons",[["head",var("T0")],["tail",list(var("T0"))]]]],["T0"]]
        ]}
    ]);
    let script = replay(&raw.to_string()).unwrap();
    assert_eq!(
        script.lines().take(2).collect::<Vec<_>>(),
        [
            "(declare-datatypes ((ZList 1)) ((par (T0) ((Nil) (Cons (head T0) (tail (ZList T0)))))))",
            "(declare-datatypes ((Tree 0)) (((Node (kids (ZList Tree))))))",
        ]
    );
    assert!(script.ends_with(
        "(assert (= t ((as Node Tree) ((as Cons (ZList Tree)) t (as Nil (ZList Tree))))))\n"
    ));
}

#[test]
fn regular_mutual_datatypes_share_one_command_after_external_dependencies() {
    let forest = |item| json!({"datatype":"Forest","args":[item]});
    let tree = |item| json!({"datatype":"Tree","args":[item]});
    let raw = json!([{"datatypes":[
        ["Tree",[["Leaf",[["value",var("A")]]],["Node",[["kids",forest(var("A"))],["shade",{"datatype":"ZShade"}]]]],["A"]],
        ["Forest",[["Empty",[]],["More",[["head",tree(var("B"))],["tail",forest(var("B"))]]]],["B"]],
        ["ZShade",[["White",[]]],[]]
    ]}]);
    let script = replay(&raw.to_string()).unwrap();
    let lines: Vec<_> = script.lines().collect();
    assert_eq!(lines.len(), 2);
    assert!(lines[0].starts_with("(declare-datatypes ((ZShade 0)) "));
    assert!(lines[1].starts_with("(declare-datatypes ((Forest 1) (Tree 1)) "));
    assert!(lines[1].contains("(head (Tree B))"));
    assert!(lines[1].contains("(kids (Forest A)) (shade ZShade)"));
}

#[test]
fn a_forward_datatype_reference_inside_a_sort_argument_is_a_dependency() {
    let raw = json!([{"datatypes":[
        ["AHolder",[["Hold",[["field",{"sort":"Bucket","args":[{"datatype":"ZItem"}]}]]]],[]],
        ["ZItem",[["Item",[]]],[]]
    ]}]);
    let script = replay(&raw.to_string()).unwrap();
    assert_eq!(
        script,
        concat!(
            "(declare-sort Bucket 1)\n",
            "(declare-datatypes ((ZItem 0)) (((Item))))\n",
            "(declare-datatypes ((AHolder 0)) (((Hold (field (Bucket ZItem))))))\n",
        )
    );
}

#[test]
fn datatype_formals_cannot_capture_native_sort_heads_or_other_formals() {
    let box_sort =
        |item| json!({"datatype":"Box","args":[item,var("$caffeine.snapshot.formal.1")]});
    let raw = json!([{"datatypes":[
        ["Box",[["Nil",[]],["Pack",[
            ["item",var("T0")],
            ["tail",box_sort(var("T0"))],
            ["marker",{"datatype":"T0"}],
            ["carrier","$caffeine.snapshot.formal.0"]
        ]]],["T0","$caffeine.snapshot.formal.1"]],
        ["T0",[["Marker",[]]],[]]
    ]}]);
    let script = replay(&raw.to_string()).unwrap();
    assert_eq!(
        script,
        concat!(
            "(declare-sort |$caffeine.snapshot.formal.0| 0)\n",
            "(declare-datatypes ((T0 0)) (((Marker))))\n",
            "(declare-datatypes ((Box 2)) ((par (|$caffeine.snapshot.formal.2| |$caffeine.snapshot.formal.1|) ",
            "((Nil) (Pack (item |$caffeine.snapshot.formal.2|) ",
            "(tail (Box |$caffeine.snapshot.formal.2| |$caffeine.snapshot.formal.1|)) ",
            "(marker T0) (carrier |$caffeine.snapshot.formal.0|))))))\n"
        )
    );
}

#[test]
fn datatype_testers_and_selectors_use_the_instantiated_rank() {
    let ty = json!({"datatype":"Box","args":["Int"]});
    let one = app("1", 512, json!("Int"), vec![]);
    let wrapped = app("wrap", 2048, ty, vec![one.clone()]);
    let selector = app("get", 2051, json!("Int"), vec![wrapped.clone()]);
    let raw = json!([
        app("wrap",2050,json!("Bool"),vec![wrapped]),
        app("=",258,json!("Bool"),vec![selector,one]),
        {"datatypes":[["Box",[["wrap",[["get",var("T")]]]],["T"]]]}
    ]);
    let script = replay(&raw.to_string()).unwrap();
    assert!(script.contains("((_ is wrap) ((as wrap (Box Int)) 1))"));
    assert!(script.contains("((as get Int) ((as wrap (Box Int)) 1))"));
}

#[test]
fn schematic_skolem_functions_keep_their_single_rank_and_pattern() {
    let seed = |sort: Value| fun("seed", sort, vec![]);
    let head = |sort: Value| fun("x!0", sort, vec![json!(["var", 0, "K"])]);
    let pred = |sort: Value| fun("p", json!("Bool"), vec![seed(sort.clone()), head(sort)]);
    let poly = pred(var("A"));
    let specialized = pred(json!("U"));
    let raw = json!([
        forall(json!([["z","K"]]),poly.clone(),json!([[poly]])),
        forall(json!([["z","K"]]),specialized,json!([])),
        {"schemes":[["p",[var("A"),var("A")],"Bool"],["seed",[],var("A")],["x!0",["K"],var("A")]]}
    ]);
    let script = replay(&raw.to_string()).unwrap();
    assert_eq!(script.matches("(declare-fun x!0 ").count(), 1);
    assert!(script.contains(":pattern ((p (as seed A) ((as x!0 A) z)))"));
    assert!(script.contains("(p (as seed U) ((as x!0 U) z))"));
}

#[test]
fn incompatible_rank_unbound_sort_or_unquoted_injection_are_rejected() {
    let u = fun("u", json!("U"), vec![]);
    let v = fun("v", json!("V"), vec![]);
    let bad_rank = json!([
        fun("p", json!("Bool"), vec![u, v]),
        {"schemes":[["p",[var("A"),var("A")],"Bool"]]}
    ]);
    let cases = [
        bad_rank,
        json!([fun("p", json!("Bool"), vec![fun("seed", var("A"), vec![])])]),
        json!([fun("x|) (check-sat)", json!("Bool"), vec![])]),
        json!([fun("x", json!({"datatype":"Missing","args":[]}), vec![])]),
        json!([forall(
            json!([["z", "Bool"]]),
            json!(["var",0,{"var":"A"}]),
            json!([])
        )]),
        json!([app(
            "not",
            260,
            json!("Bool"),
            vec![fun("p", json!("Bool"), vec![])]
        )]),
        json!([{"datatypes":[["Bad",[["ctor",[["field",var("Unknown")]]]],["T"]]]}]),
    ];
    for raw in cases {
        assert!(replay(&raw.to_string()).is_err(), "{raw}");
    }
}

#[test]
fn harmless_delimiters_inside_a_captured_symbol_are_quoted() {
    let raw = json!([fun("x) (check-sat", json!("Bool"), vec![])]);
    let script = replay(&raw.to_string()).unwrap();
    assert_eq!(
        script,
        "(declare-fun |x) (check-sat| () Bool)\n(assert |x) (check-sat|)\n"
    );
}
