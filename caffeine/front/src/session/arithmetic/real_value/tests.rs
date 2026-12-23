use super::*;

fn literal(ratio: &str) -> Expr {
    Expr::Name(format!("$real.{ratio}"))
}

fn quotient(left: Expr, right: Expr) -> Expr {
    Expr::App("$real.div".into(), vec![left, right])
}

#[test]
fn closed_real_quotients_use_exact_signs_and_fixed_zero() {
    let negative = quotient(literal("2/3"), literal("-5/7"));
    assert_eq!(fraction(&negative), Some(((-14).into(), 15.into())));
    let zero = quotient(negative, literal("0/1"));
    assert_eq!(fraction(&zero), Some((BigInt::ZERO, 1.into())));
    assert!(fraction(&quotient(Expr::Name("x".into()), literal("0/1"))).is_none());

    let mut wide = literal("1/1");
    for _ in 0..LITERAL_DEPTH {
        wide = quotient(wide, literal("1/1"));
    }
    assert!(fraction(&wide).is_none());
}

#[test]
fn preserve_decimals_and_write_noninteger_weights_with_an_explicit_call() {
    for (internal, expected) in [
        ("$real.2/5", "0.4"),
        ("$real.-1/125", "-0.008"),
        ("$real.17/4", "4.25"),
        ("$real.6/1", "6.0"),
    ] {
        assert_eq!(decimal(internal).as_deref(), Some(expected));
    }
    assert!(decimal("$real.1/3").is_none());
    assert_eq!(weight(&(-6).into(), &8.into()), "divReal(-3.0, 4.0)");
    assert_eq!(weight(&6.into(), &3.into()), "2");
    assert_eq!(value(&6.into(), &3.into()), "2.0");
}
