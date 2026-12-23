use super::*;
use crate::core::{Kind, Locals};
use crate::syntax::division::Convention;
use crate::syntax::{Constructor, Decl, Expr, Param};
use num_bigint::BigInt;

mod real_division;

const POS: Pos = Pos { line: 1, column: 1 };

fn declaration(name: &str, kind: DeclKind) -> Decl {
    Decl {
        name: name.into(),
        kind,
        pos: POS,
        sort_params: Vec::new(),
    }
}

fn rank(name: &str, inputs: &[&str], output: &str) -> Decl {
    declaration(
        name,
        DeclKind::Function(inputs.iter().map(|s| (*s).into()).collect(), output.into()),
    )
}

fn apply(name: &str, args: &[&str]) -> Expr {
    Expr::App(
        name.into(),
        args.iter().map(|s| Expr::Name((*s).into())).collect(),
    )
}

fn environment(declarations: &[Decl]) -> Env {
    let mut env = Env::default();
    for d in declarations {
        env.declare(d, |_| false).unwrap();
    }
    env
}

#[test]
fn neutral_operations_lower_only_to_declared_typed_ranks() {
    let mut env = environment(&[
        declaration("Int", DeclKind::Sort),
        declaration("Real", DeclKind::Sort),
        rank("$int.-1", &[], "Int"),
        rank("$real.-1/1", &[], "Real"),
    ]);
    let locals = Locals::from([("i".into(), "Int".into()), ("r".into(), "Real".into())]);
    for (domain, local) in [("Int", "i"), ("Real", "r")] {
        let prefix = domain.to_lowercase();
        for (operator, result) in [
            ("add", domain),
            ("mul", domain),
            ("lt", BOOL),
            ("le", BOOL),
            ("gt", BOOL),
            ("ge", BOOL),
        ] {
            let fixed = format!("${prefix}.{operator}");
            env.declare(&rank(&fixed, &[domain, domain], result), |_| false)
                .unwrap();
            let neutral = env
                .lower(
                    &apply(&format!("$scalar.{operator}"), &[local, local]),
                    &locals,
                    POS,
                )
                .unwrap();
            let direct = env
                .lower(&apply(&fixed, &[local, local]), &locals, POS)
                .unwrap();
            assert_eq!(neutral, direct);
            assert_eq!(neutral.sort(), result);
        }
        let unit = if domain == "Real" {
            "$real.-1/1"
        } else {
            "$int.-1"
        };
        let negative = env
            .lower(&apply("$scalar.neg", &[local]), &locals, POS)
            .unwrap();
        let product = env
            .lower(
                &apply(&format!("${prefix}.mul"), &[unit, local]),
                &locals,
                POS,
            )
            .unwrap();
        assert_eq!(negative, product);
    }
    assert!(env.signatures().keys().all(|name| !scalar_name(name)));
}

#[test]
fn refuses_mixed_operands_unsupported_scalar_forms_and_undeclared_rank() {
    let env = environment(&[
        declaration("Int", DeclKind::Sort),
        declaration("Real", DeclKind::Sort),
        rank("$int.add", &["Int", "Int"], "Int"),
        rank("$int.div", &["Int", "Int"], "Int"),
        rank("$real.add", &["Real", "Real"], "Real"),
    ]);
    let locals = Locals::from([
        ("i".into(), "Int".into()),
        ("r".into(), "Real".into()),
        ("b".into(), BOOL.into()),
    ]);
    for bad in [
        apply("$scalar.add", &["i", "r"]),
        apply("$scalar.add", &["r", "i"]),
        apply("$scalar.add", &["b", "b"]),
        apply("$scalar.add", &["r"]),
        apply("$scalar.neg", &["r", "r"]),
        apply("$scalar.div", &["i", "i"]),
        apply("$scalar.mul", &["r", "r"]),
        apply("$int.div", &["r", "r"]),
        apply("$int.add", &["r", "r"]),
        apply("$real.add", &["i", "i"]),
    ] {
        assert!(env.lower(&bad, &locals, POS).is_err(), "{bad:?}");
    }
}

#[test]
fn checked_real_literals_print_with_an_unambiguous_real_spelling() {
    let env = environment(&[
        declaration("Real", DeclKind::Sort),
        rank("$real.0/1", &[], "Real"),
        rank("$real.2/1", &[], "Real"),
        rank("$real.-1/3", &[], "Real"),
        rank("$real.add", &["Real", "Real"], "Real"),
    ]);
    for (name, rendered) in [
        ("$real.0/1", "0.0"),
        ("$real.2/1", "2.0"),
        ("$real.-1/3", "divReal(-1.0, 3.0)"),
    ] {
        let term = env
            .lower(&Expr::Name(name.into()), &Locals::new(), POS)
            .unwrap();
        assert_eq!(term.to_string(), rendered);
        assert!(matches!(term.kind(), Kind::App(head, args) if head == name && args.is_empty()));
    }
    let term = env
        .lower(
            &apply("$scalar.add", &["$real.2/1", "$real.-1/3"]),
            &Locals::new(),
            POS,
        )
        .unwrap();
    assert_eq!(term.to_string(), "(2.0 + divReal(-1.0, 3.0))");
}

#[test]
fn all_named_division_ranks_stay_integer_and_print_as_calls() {
    let mut env = environment(&[
        declaration("Int", DeclKind::Sort),
        declaration("Real", DeclKind::Sort),
    ]);
    let locals = Locals::from([("n".into(), "Int".into()), ("d".into(), "Int".into())]);
    for convention in [Convention::Euclid, Convention::Trunc, Convention::Floor] {
        for name in [convention.quotient(), convention.remainder()] {
            for forged in [
                rank(name, &["Int"], "Int"),
                rank(name, &["Int", "Real"], "Int"),
                rank(name, &["Real", "Real"], "Real"),
                rank(name, &["Int", "Int"], BOOL),
            ] {
                assert!(env.declare(&forged, |_| false).is_err(), "{forged:?}");
            }
            env.declare(&rank(name, &["Int", "Int"], "Int"), |_| false)
                .unwrap();
            let term = env.lower(&apply(name, &["n", "d"]), &locals, POS).unwrap();
            assert_eq!(term.sort(), "Int");
            assert_eq!(
                term.to_string(),
                format!("{}(n, d)", division::name(name).unwrap())
            );
        }
    }
}

#[test]
fn rejects_noncanonical_rationals_wrong_ranks_and_reserved_aliases() {
    let mut env = environment(&[
        declaration("Int", DeclKind::Sort),
        declaration("Real", DeclKind::Sort),
    ]);
    for literal in [
        "1", "0.5", "2/4", "1/0", "0/0", "1/-2", "+1/2", "01/2", "1/02", "-0/1", "0/2", "1/2/3",
    ] {
        let forged = rank(&format!("$real.{literal}"), &[], "Real");
        assert!(env.declare(&forged, |_| false).is_err(), "{literal}");
        assert!(!env.known(&forged.name));
    }
    for forged in [
        rank("$real.1/2", &["Real"], "Real"),
        rank("$real.1/2", &[], "Int"),
        rank("$real.lt", &["Real", "Real"], "Real"),
        rank("$real.mul", &["Real", "Int"], "Real"),
        rank("$real.div", &["Real", "Int"], "Real"),
        rank("$int.add", &["Real", "Real"], "Real"),
        rank("$scalar.neg", &["Real"], "Real"),
        declaration("$scalar.lt", DeclKind::Sort),
    ] {
        assert!(env.declare(&forged, |_| false).is_err(), "{forged:?}");
        assert!(!env.known(&forged.name));
    }
}

#[test]
fn reserves_real_before_its_sort_declaration_but_allows_a_sort_actual() {
    let mut env = Env::default();
    let constructor = |name: &str| Constructor {
        name: name.into(),
        fields: Vec::new(),
    };
    let datatype = |name, ctor| declaration(name, DeclKind::Data(vec![constructor(ctor)]));
    for d in [
        datatype("Real", "Empty"),
        datatype("Container", "Real"),
        datatype("Container", "$real.0/1"),
    ] {
        assert!(env.declare_datatypes(&[d], |_| false).is_err());
    }
    assert!(env.declare(&rank("Real", &[], BOOL), |_| false).is_err());
    let mut generic = rank("sample", &[], "Real");
    generic.sort_params.push("Real".into());
    assert!(env.declare(&generic, |_| false).is_err());
    let mut scheme = datatype("Container", "Empty");
    scheme.sort_params.push("Real".into());
    assert!(env.declare_datatypes(&[scheme], |_| false).is_err());
    for name in ["Real", "$scalar.add", "$real.1/2"] {
        let spec = declaration(name, DeclKind::Axiom(Vec::new(), Expr::False));
        assert!(
            crate::check(&[spec], None)
                .unwrap_err()
                .message
                .contains("reserved declaration name")
        );
    }
    let param = Param {
        name: "Real".into(),
        sort: BOOL.into(),
    };
    let forall = Expr::Forall(param.clone(), Box::new(Expr::False));
    assert!(env.lower(&forall, &Locals::new(), POS).is_err());
    let spec = declaration("p", DeclKind::Axiom(vec![param], Expr::False));
    assert!(
        crate::check(&[spec], None)
            .unwrap_err()
            .message
            .contains("reserved parameter name")
    );
    env.declare(&declaration("Real", DeclKind::Sort), |_| false)
        .unwrap();
    generic.sort_params = vec!["A".into()];
    generic.kind = DeclKind::Function(Vec::new(), "A".into());
    env.declare(&generic, |_| false).unwrap();
    assert_eq!(
        env.lower(&Expr::Name("sample[Real]".into()), &Locals::new(), POS)
            .unwrap()
            .sort(),
        "Real"
    );
}

#[test]
fn limits_literal_width_and_pays_against_one_environment_budget() {
    let mut env = environment(&[declaration("Real", DeclKind::Sort)]);
    let beyond = BigInt::from(1_u8) << 4096_usize;
    let widest = &beyond - 1_u32;
    let unchecked = rank(&format!("$real.{beyond}/1"), &[], "Real");
    assert!(
        env.declare(&unchecked, |_| false)
            .unwrap_err()
            .message
            .contains("validation limit")
    );
    assert!(!env.known(&unchecked.name));
    let before = env.real_literal_work;
    env.declare(&rank(&format!("$real.{widest}/1"), &[], "Real"), |_| false)
        .unwrap();
    assert!(env.real_literal_work > before);

    let small = rank("$real.2/3", &[], "Real");
    let before = env.real_literal_work;
    let mut probe = env.clone();
    probe.declare(&small, |_| false).unwrap();
    let cost = probe.real_literal_work - before;
    env.real_literal_work = REAL_LITERALS - cost;
    env.declare(&small, |_| false).unwrap();
    assert_eq!(env.real_literal_work, REAL_LITERALS);
    let next = rank("$real.4/5", &[], "Real");
    assert!(
        env.declare(&next, |_| false)
            .unwrap_err()
            .message
            .contains("validation limit")
    );
    assert!(!env.known(&next.name));
}
