use super::{app, named, parse};
use caffeine_kernel::syntax::{DeclKind, Level, Measure, Proof, ProofKind};

fn measured(document: &super::super::Document) -> (&Measure, &Proof) {
    let declaration = document.decls.iter().find(|decl| decl.name == "t").unwrap();
    let DeclKind::Theorem { proof, .. } = &declaration.kind else {
        panic!("expected proof");
    };
    let ProofKind::Measured { measure, proof } = &proof.kind else {
        panic!("expected a measured proof");
    };
    (measure, proof)
}

#[test]
fn scalar_levels_and_structural_collections_share_one_ordered_list() {
    let source = "data N = Z | S(N)
constant limit: Int
spec t(n: N, i: Int, m: N) { show true }
proof t {
    decreases n, limit - i,
        (i + 1), multiset(n, m), i rank 3
    close
}
";
    let document = parse(source).unwrap();
    let (measure, _) = measured(&document);
    let offset = app("$int.mul", vec![named("$int.-1"), named("i")]);
    assert_eq!(
        measure.levels,
        [
            Level::Param(0),
            Level::Integer(app("$int.add", vec![named("limit"), offset])),
            Level::Integer(app("$int.add", vec![named("i"), named("$int.1")])),
            Level::Multiset(vec![0, 2]),
            Level::Integer(named("i")),
        ]
    );
    assert_eq!(measure.rank, 3);
    assert_eq!(
        &source[document.measure_slots["t"].clone()],
        "decreases n, limit - i,\n        (i + 1), multiset(n, m), i rank 3"
    );
}

#[test]
fn an_integer_measure_registers_the_ranks_for_a_synthetic_decrease() {
    let source = "spec t(i: Int) { show true }\nproof t {\n    decreases i\n    close\n}";
    let document = parse(source).unwrap();
    let (measure, _) = measured(&document);
    assert_eq!(measure.levels, [Level::Integer(named("i"))]);
    let rank = |name| {
        &document
            .decls
            .iter()
            .find(|decl| decl.name == name)
            .unwrap()
            .kind
    };
    assert_eq!(*rank("$int.0"), DeclKind::Function(vec![], "Int".into()));
    for operator in ["$int.lt", "$int.le"] {
        assert_eq!(
            *rank(operator),
            DeclKind::Function(vec!["Int".into(), "Int".into()], "Bool".into())
        );
    }
}

#[test]
fn measure_calls_are_terms_while_proof_uses_select_equations() {
    let source = "data N = Z | S(N)
def len(t: N) -> Int {
    len(Z) = 0
    len(S(k)) = len(k) + 1
}
spec t(n: N) { show true }
proof t {
    decreases len(n)
    use len(S(n))
    close
}
";
    let document = parse(source).unwrap();
    let (measure, body) = measured(&document);
    assert_eq!(
        measure.levels,
        [Level::Integer(app("len", vec![named("n")]))]
    );
    let ProofKind::Close { lines, .. } = &body.kind else {
        panic!("expected linear proof");
    };
    let use_line = lines[0].as_use().unwrap();
    assert_eq!(use_line.name, "len_S");
    assert_eq!(use_line.args, [named("n")]);
}

#[test]
fn structural_search_leaves_a_written_integer_measure_alone() {
    let source = "data N = Z | S(N)
spec t(n: N, i: Int) { show n = n }
proof t {
    decreases i
    match n {
        Z { close }
        S(k) {
            use t(k, i)
            close
        }
    }
}
";
    let inspect = |text: &str| -> serde_json::Value {
        serde_json::from_str(&crate::service::termination_source(text)).unwrap()
    };
    let with_measure = inspect(source);
    assert!(
        with_measure["groups"][0]["proposal"].is_null(),
        "{with_measure}"
    );
    assert!(with_measure["edited"].is_null(), "{with_measure}");
    let no_measure = inspect(&source.replace("    decreases i\n", ""));
    assert_eq!(
        no_measure["groups"][0]["proposal"]["t"], "decreases n",
        "{no_measure}"
    );
}
