use super::{EMBED, REAL};
use crate::core::arithmetic::{
    Budget, Checker, Failure, Result, Rule,
    normalize::{INT, literal_floor},
};
use crate::core::{BOOL, Kind, Term};
use num_bigint::BigInt;

fn app(sort: &str, name: &str, args: Vec<Term>) -> Term {
    Term::new(sort, Kind::App(name.into(), args))
}

fn int(spelling: &str) -> Term {
    app(INT, &format!("$int.{spelling}"), vec![])
}

fn real(spelling: &str) -> Term {
    app(REAL, &format!("$real.{spelling}"), vec![])
}

fn local(sort: &str, name: &str) -> Term {
    Term::new(sort, Kind::Local(name.into()))
}

fn embed(term: Term) -> Term {
    app(REAL, EMBED, vec![term])
}

fn floor(term: Term) -> Term {
    app(INT, "$mixed.floor", vec![term])
}

fn norm(left: Term, right: Term) -> Result<()> {
    Checker::default().check(&Term::eq(left, right), Rule::Norm)
}

#[test]
fn distributes_an_embedding_over_integer_ring_operations() {
    let n = local(INT, "n");
    let m = local(INT, "m");
    let product = app(INT, "$int.mul", vec![n.clone(), m.clone()]);
    let left = embed(app(INT, "$int.add", vec![product, int("-2")]));
    let product = app(REAL, "$real.mul", vec![embed(m), embed(n)]);
    let right = app(REAL, "$real.add", vec![real("-2/1"), product]);
    norm(left, right).unwrap();
}

#[test]
fn opaque_int_leaves_match_the_explicit_typed_embedding() {
    let opaque = app(INT, "value[Int]", vec![local(INT, "n")]);
    let quotient = app(INT, "$int.div", vec![local(INT, "n"), int("-2")]);
    let left = embed(app(INT, "$int.add", vec![opaque.clone(), quotient.clone()]));
    let right = app(
        REAL,
        "$real.add",
        vec![embed(quotient), embed(opaque.clone())],
    );
    norm(left, right).unwrap();
    let other = app(INT, "value[Real]", vec![local(INT, "n")]);
    assert!(matches!(
        norm(embed(opaque), embed(other)),
        Err(Failure::Invalid(_))
    ));
    assert!(matches!(
        norm(embed(local(INT, "same")), local(REAL, "same")),
        Err(Failure::Invalid(_))
    ));
}

#[test]
fn a_real_product_can_use_an_embedded_integer_factor() {
    let real_factor = local(REAL, "r");
    let n = local(INT, "n");
    let left = app(BOOL, "$real.ge", vec![real_factor.clone(), real("0/1")]);
    let right = app(BOOL, "$real.ge", vec![embed(n.clone()), real("0/1")]);
    let pair = app(REAL, "$real.mul", vec![embed(n), real_factor]);
    let target = app(BOOL, "$real.ge", vec![pair, real("0/1")]);
    Checker::default()
        .check(&target, Rule::Product(&left, &right))
        .unwrap();
}

#[test]
fn normalizes_exact_floor_round_trips_in_both_domains() {
    let n = local(INT, "n");
    let sum = app(INT, "$int.add", vec![n.clone(), int("2")]);
    norm(floor(embed(sum.clone())), sum).unwrap();
    norm(embed(floor(embed(n.clone()))), embed(n)).unwrap();
    let opaque = floor(local(REAL, "x"));
    norm(floor(embed(opaque.clone())), opaque).unwrap();
}

#[test]
fn floor_uses_the_signed_euclidean_quotient_and_reports_an_exact_residual() {
    for (literal, quotient, nonzero) in [
        ("-13/10", -2, true),
        ("13/10", 1, true),
        ("-2/1", -2, false),
        ("3/1", 3, false),
        ("0/1", 0, false),
    ] {
        let value = real(literal);
        let (floor_value, residual) = literal_floor(&value, &mut Budget::new()).unwrap();
        assert_eq!(floor_value, BigInt::from(quotient));
        assert_eq!(residual, nonzero);
        norm(floor(value), int(&quotient.to_string())).unwrap();
    }
    assert!(matches!(
        norm(floor(real("-13/10")), int("-1")),
        Err(Failure::Invalid(_))
    ));
}

#[test]
fn keeps_nonliteral_floors_opaque_and_does_not_distribute_them() {
    let a = real("3/5");
    let sum = app(REAL, "$real.add", vec![a.clone(), a.clone()]);
    let separate = app(INT, "$int.add", vec![floor(a.clone()), floor(a)]);
    assert!(matches!(
        norm(floor(sum.clone()), separate),
        Err(Failure::Invalid(_))
    ));
    norm(floor(sum.clone()), floor(sum)).unwrap();
}

#[test]
fn rejects_forged_casts_and_floor_operands() {
    let bad_embedding = embed(local(REAL, "x"));
    assert!(matches!(
        norm(bad_embedding, real("0/1")),
        Err(Failure::Invalid(_))
    ));
    let bad_floor = floor(int("1"));
    assert!(matches!(
        norm(bad_floor, int("1")),
        Err(Failure::Invalid(_))
    ));
    for term in [int("1"), local(REAL, "x"), real("1/0"), real("1/-3")] {
        assert!(matches!(
            literal_floor(&term, &mut Budget::new()),
            Err(Failure::Invalid(_))
        ));
    }
}

#[test]
fn literal_floor_is_exact_at_maximum_coefficient_width_and_charges_the_shared_budget() {
    let magnitude = (BigInt::from(1_u8) << 4096_usize) - 1_u8;
    let value = real(&format!("-{magnitude}/2"));
    let mut work = Budget::new();
    let starting = work.remaining();
    let actual = literal_floor(&value, &mut work).unwrap();
    assert_eq!(actual, (-(BigInt::from(1_u8) << 4095_usize), true));
    let cost = starting - work.remaining();
    let mut insufficient = Budget::limited(cost - 1);
    assert!(matches!(
        literal_floor(&value, &mut insufficient),
        Err(Failure::Limit)
    ));
    assert_eq!(insufficient.remaining(), 0);
    let mut exact = Budget::limited(cost);
    assert_eq!(literal_floor(&value, &mut exact).unwrap(), actual);
    assert_eq!(exact.remaining(), 0);
}

#[test]
fn erased_cast_and_floor_nodes_still_consume_depth() {
    let mut term = int("0");
    for _ in 0..64 {
        term = floor(embed(term));
    }
    assert!(matches!(norm(term, int("0")), Err(Failure::Limit)));
}
