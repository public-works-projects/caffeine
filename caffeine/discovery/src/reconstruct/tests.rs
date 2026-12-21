use super::application::Step;
use super::render::render_application;
use super::*;
use caffeine_kernel::syntax::Param;

fn name(s: &str) -> Expr {
    Expr::Name(s.into())
}

fn app(f: &str, args: impl Into<Vec<Expr>>) -> Expr {
    Expr::App(f.into(), args.into())
}

fn all(x: &str, sort: &str, body: Expr) -> Expr {
    Expr::Forall(
        Param {
            name: x.into(),
            sort: sort.into(),
        },
        Box::new(body),
    )
}

fn implies(a: Expr, b: Expr) -> Expr {
    Expr::Imp(Box::new(a), Box::new(b))
}

fn eq(a: Expr, b: Expr) -> Expr {
    Expr::Eq(Box::new(a), Box::new(b))
}

fn obligation(goal: Expr) -> Obligation {
    Obligation {
        theorem: "demo".into(),
        case: None,
        auto: true,
        locals: BTreeMap::new(),
        globals: BTreeMap::new(),
        hypotheses: BTreeMap::new(),
        goal,
        original: String::new(),
        signatures: BTreeMap::new(),
        reserved: BTreeSet::new(),
    }
}

fn declares(goal: &mut Obligation, f: &str, inputs: &[&str], result: &str) {
    goal.signatures.insert(
        f.into(),
        (
            inputs.iter().map(|s| s.to_string()).collect(),
            result.into(),
        ),
    );
}

#[test]
fn reconstructs_a_renamed_chain_with_noise_and_wrong_hints() {
    let node = name("origin");
    let next = |x| app("advance", [x]);
    let live = |x| app("live", [x]);
    let mut goal = obligation(live(next(next(node.clone()))));
    declares(&mut goal, "advance", &["Node"], "Node");
    declares(&mut goal, "live", &["Node"], "Bool");
    goal.locals.insert("origin".into(), "Node".into());
    goal.globals.insert(
        "promote".into(),
        all(
            "step",
            "Node",
            implies(live(name("step")), live(next(name("step")))),
        ),
    );
    goal.hypotheses.insert("seed".into(), live(node));
    goal.hypotheses.insert("noise".into(), app("unrelated", []));
    let bindings = [
        ("promote".into(), vec![name("unknown_skolem")]),
        ("promote".into(), vec![name("_")]),
        ("promote".into(), vec![app("advance", [])]),
    ];
    assert_eq!(
        reconstruct(&goal, &bindings).unwrap(),
        "promote(advance(origin))(promote(origin)(seed))",
    );
}

#[test]
fn a_valid_hint_prioritizes_a_provable_specialization() {
    let eligible = |x| app("eligible", [x]);
    let mut goal = obligation(app("approved", []));
    declares(&mut goal, "eligible", &["Person"], "Bool");
    declares(&mut goal, "approved", &[], "Bool");
    for (n, ty) in [
        ("alice", "Person"),
        ("bob", "Person"),
        ("carol", "Person"),
        ("floor", "Level"),
    ] {
        goal.locals.insert(n.into(), ty.into());
    }
    goal.globals.insert(
        "admit".into(),
        all(
            "who",
            "Person",
            implies(eligible(name("who")), app("approved", [])),
        ),
    );
    goal.hypotheses
        .insert("okAlice".into(), eligible(name("alice")));
    goal.hypotheses
        .insert("okBob".into(), eligible(name("bob")));
    assert_eq!(reconstruct(&goal, &[]).unwrap(), "admit(alice)(okAlice)");
    let bindings = [
        ("ignored".into(), vec![name("bob")]),
        ("admit".into(), vec![name("floor")]),
        ("admit".into(), vec![name("carol")]),
        ("admit".into(), vec![name("bob")]),
    ];
    assert_eq!(reconstruct(&goal, &bindings).unwrap(), "admit(bob)(okBob)");
    assert_eq!(
        reconstruct(&goal, &[("admit".into(), vec![name("carol")])]).unwrap(),
        "admit(alice)(okAlice)",
    );
}

fn evaluate(expr: &str, store: &str) -> Expr {
    app("evaluate", [name(expr), name(store)])
}

fn sibling_goal() -> Obligation {
    let combine = |store| {
        app(
            "combine",
            [name("operator"), evaluate("a", store), evaluate("b", store)],
        )
    };
    let mut goal = obligation(eq(combine("s"), combine("t")));
    for (p, ty) in [
        ("s", "Store"),
        ("t", "Store"),
        ("a", "Tree"),
        ("b", "Tree"),
        ("operator", "Operator"),
    ] {
        goal.locals.insert(p.into(), ty.into());
    }
    declares(&mut goal, "read", &["Store", "Key"], "Value");
    declares(&mut goal, "keys", &["Key", "Tree"], "Bool");
    declares(&mut goal, "evaluate", &["Tree", "Store"], "Value");
    declares(
        &mut goal,
        "combine",
        &["Operator", "Value", "Value"],
        "Value",
    );
    add_sibling_premises(&mut goal);
    goal
}

fn add_sibling_premises(goal: &mut Obligation) {
    let read = |store, key| app("read", [name(store), key]);
    let keys = |key, expr| app("keys", [key, name(expr)]);
    let same_on = |key: Expr| eq(read("s", key.clone()), read("t", key));
    let child_eq = |expr| eq(evaluate(expr, "s"), evaluate(expr, "t"));
    let x = "key";
    let parent = Expr::Or(Box::new(keys(name(x), "a")), Box::new(keys(name(x), "b")));
    goal.hypotheses.insert(
        "onParent".into(),
        all(x, "Key", implies(parent, same_on(name(x)))),
    );
    for (fact, child, bound) in [("ihA", "a", "k1"), ("ihB", "b", "k2")] {
        goal.hypotheses.insert(
            fact.into(),
            implies(
                all(
                    bound,
                    "Key",
                    implies(keys(name(bound), child), same_on(name(bound))),
                ),
                child_eq(child),
            ),
        );
    }
}

#[test]
fn sibling_proofs_use_the_corresponding_disjunction_intro() {
    let goal = sibling_goal();
    let proof = reconstruct(&goal, &[]).unwrap();
    assert_eq!(
        proof,
        concat!(
            "congr combine(operator, _, _)(\n",
            "    ihA(fun x hx => onParent(x)(orLeft(hx))),\n",
            "    ihB(fun x hx => onParent(x)(orRight(hx)))\n",
            ")",
        ),
    );
}

#[test]
fn introduction_names_avoid_reserved_globals_and_active_bindings() {
    let mut goal = obligation(all(
        "key",
        "S",
        all(
            "other",
            "S",
            implies(app("p", [name("key")]), app("p", [name("key")])),
        ),
    ));
    declares(&mut goal, "p", &["S"], "Bool");
    goal.reserved.insert("x".into());
    goal.locals.insert("x1".into(), "S".into());
    goal.hypotheses.insert("hx".into(), Expr::False);
    assert_eq!(reconstruct(&goal, &[]).unwrap(), "fun x2 x3 hx1 => hx1");
}

#[test]
fn rendering_groups_term_arguments_across_each_universal_prefix() {
    let var = Param {
        name: "i".into(),
        sort: "S".into(),
    };
    let formula = Expr::False;
    let steps = [
        Step::Specialize(&var),
        Step::Specialize(&var),
        Step::Apply(&formula),
        Step::Specialize(&var),
        Step::Specialize(&var),
        Step::Apply(&formula),
        Step::Apply(&formula),
    ];
    let args = ["a", "f(b)", "h", "c", "g(d)", "h1", "h2"].map(str::to_owned);
    assert_eq!(
        render_application("lemma", &steps, &args),
        "lemma(a, f(b))(h)(c, g(d))(h1)(h2)"
    );
}

#[test]
fn unsupported_consequence_of_inconsistency_does_not_produce_a_proof() {
    let mut goal = obligation(app("unsupported", []));
    declares(&mut goal, "unsupported", &[], "Bool");
    goal.hypotheses.insert("contradiction".into(), Expr::False);
    assert!(reconstruct(&goal, &[]).is_err());
}

#[test]
fn matching_cannot_assign_distinct_values_to_one_binder() {
    let mut goal = obligation(app("rel", [name("a"), name("b")]));
    declares(&mut goal, "rel", &["S", "S"], "Bool");
    goal.locals
        .extend([("a".into(), "S".into()), ("b".into(), "S".into())]);
    goal.globals.insert(
        "diagonal".into(),
        all("x", "S", app("rel", [name("x"), name("x")])),
    );
    assert!(reconstruct(&goal, &[]).is_err());
}
