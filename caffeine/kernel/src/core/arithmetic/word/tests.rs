use super::*;
use crate::core::arithmetic::Failure;

fn sort(bits: u32) -> String {
    format!("Word[{bits}]")
}

fn app(result: impl Into<std::sync::Arc<str>>, name: &str, args: Vec<Term>) -> Term {
    Term::new(result, Kind::App(name.into(), args))
}

fn literal(bits: u32, value: u64) -> Term {
    app(sort(bits), &format!("$word.{bits}.{value}"), vec![])
}

fn operation(op: &str, a: Term, b: Term) -> Term {
    app(a.sort().to_owned(), op, vec![a, b])
}

fn predicate_goal(op: &str, a: Term, b: Term) -> Term {
    app(BOOL, op, vec![a, b])
}

fn local(bits: u32, name: &str) -> Term {
    Term::new(sort(bits), Kind::Local(name.into()))
}

fn negate(t: Term) -> Term {
    Term::imp(t, Term::new(BOOL, Kind::False))
}

fn admit(t: Term) {
    check(&mut Budget::new(), &t).unwrap();
}

fn reject(t: Term) {
    assert!(matches!(
        check(&mut Budget::new(), &t),
        Err(Failure::Invalid(_))
    ));
}

#[test]
fn byte_wrap_and_overflow_use_the_original_operands() {
    let bit = |value| literal(8, value);
    let add = |a| operation("$word.add", bit(a), bit(1));
    admit(Term::eq(add(255), bit(0)));
    admit(negate(Term::eq(add(255), bit(1))));
    reject(Term::eq(add(255), bit(1)));
    admit(Term::eq(add(127), bit(128)));
    admit(predicate_goal("$word.uaddo", bit(255), bit(1)));
    admit(negate(predicate_goal("$word.saddo", bit(255), bit(1))));
    admit(predicate_goal("$word.saddo", bit(127), bit(1)));
    admit(negate(predicate_goal("$word.uaddo", bit(127), bit(1))));
    reject(negate(predicate_goal("$word.uaddo", bit(255), bit(1))));

    let sub = operation("$word.sub", bit(0), bit(128));
    admit(Term::eq(sub, bit(128)));
    admit(predicate_goal("$word.ssubo", bit(0), bit(128)));
    admit(predicate_goal("$word.usubo", bit(0), bit(128)));
    admit(negate(predicate_goal("$word.ssubo", bit(128), bit(128))));
    admit(negate(predicate_goal("$word.usubo", bit(128), bit(128))));
}

#[test]
fn public_word_working_checks_its_row_without_scalar_fallback() {
    use crate::syntax::{
        ArithmeticRule, ArithmeticStep, Decl, DeclKind, Expr, Pos, Proof, ProofKind, ProofLine,
    };

    let pos = Pos { line: 1, column: 1 };
    let byte = |value: u8| Expr::Name(format!("$word.8.{value}"));
    let predicate = |name: &str| Expr::App(name.into(), vec![byte(255), byte(1)]);
    let replay = |conclusion: Expr, rule| {
        crate::check(
            &[Decl {
                sort_params: vec![],
                pos,
                name: "example".into(),
                kind: DeclKind::Theorem {
                    params: vec![],
                    requires: vec![],
                    goal: conclusion.clone(),
                    proof: Proof {
                        pos,
                        kind: ProofKind::Close {
                            lines: vec![ProofLine::Arithmetic(ArithmeticStep {
                                pos,
                                name: "result".into(),
                                conclusion,
                                rule,
                            })],
                            complete: true,
                        },
                    },
                },
            }],
            Some("example"),
        )
    };
    assert!(replay(predicate("$word.uaddo"), ArithmeticRule::Word).is_ok());
    assert!(replay(predicate("$word.saddo"), ArithmeticRule::Word).is_err());
    assert!(replay(predicate("$word.uaddo"), ArithmeticRule::Norm).is_err());
    assert!(replay(Expr::False, ArithmeticRule::Word).is_err());
}

#[test]
fn strict_weak_and_negated_comparisons_use_the_stated_view() {
    let pair = |op, a, b| predicate_goal(op, literal(8, a), literal(8, b));
    admit(pair("$word.slt", 255, 0));
    admit(negate(pair("$word.ult", 255, 0)));
    admit(pair("$word.ult", 0, 255));
    admit(negate(pair("$word.slt", 0, 255)));
    for (strict, weak) in [("$word.slt", "$word.sle"), ("$word.ult", "$word.ule")] {
        admit(pair(weak, 128, 128));
        admit(negate(pair(strict, 128, 128)));
        reject(pair(strict, 128, 128));
        reject(negate(pair(weak, 128, 128)));
    }
}

#[test]
fn widths_one_and_sixty_four_cover_both_signed_boundaries() {
    for bits in [1, 64] {
        let zero = literal(bits, 0);
        let one = literal(bits, 1);
        let min = literal(bits, 1u64 << (bits - 1));
        let max = literal(bits, u64::MAX >> (64 - bits));
        let sum = operation("$word.add", max.clone(), one.clone());
        admit(Term::eq(sum, zero.clone()));
        admit(predicate_goal("$word.uaddo", max, one));
        admit(predicate_goal("$word.ssubo", zero.clone(), min.clone()));
        admit(predicate_goal("$word.slt", min.clone(), zero.clone()));
        admit(predicate_goal("$word.ult", zero, min));
    }
    let hi = literal(64, i64::MAX as u64);
    let lo = literal(64, i64::MIN as u64);
    let one = literal(64, 1);
    admit(Term::eq(
        operation("$word.add", hi.clone(), one.clone()),
        lo.clone(),
    ));
    admit(predicate_goal("$word.saddo", hi, one.clone()));
    admit(predicate_goal("$word.ssubo", lo, one));
}

#[test]
fn symbolic_inverse_compares_exact_typed_operands() {
    let x = local(32, "counter");
    let y = local(32, "other");
    let amount = || app(sort(32), "amount", vec![literal(8, 42)]);
    let increment = operation("$word.add", x.clone(), amount());
    let round_trip = operation("$word.sub", increment.clone(), amount());
    admit(Term::eq(round_trip.clone(), x.clone()));
    admit(Term::eq(x.clone(), round_trip.clone()));
    reject(negate(Term::eq(round_trip.clone(), x.clone())));
    reject(Term::eq(round_trip, y));
    let wrong = operation("$word.sub", increment, literal(32, 42));
    reject(Term::eq(wrong, x.clone()));
    reject(Term::eq(x.clone(), literal(32, 0)));
    reject(predicate_goal("$word.sle", x.clone(), x));
}

#[test]
fn validates_widths_ranks_arities_and_polarity() {
    let byte = literal(8, 0);
    let eq = |a, b| Term::new(BOOL, Kind::Eq(a, b));
    for (width, value) in [(0, 0), (65, 0), (8, 256), (1, 2)] {
        let term = literal(width, value);
        reject(eq(term.clone(), term));
    }
    reject(eq(byte.clone(), literal(16, 0)));
    for malformed in [
        app(sort(8), "$word.4.0", vec![]),
        app(sort(8), "$word.08.0", vec![]),
        app(sort(8), "$word.8.00", vec![]),
        app(sort(8), "$word.8.0", vec![byte.clone()]),
        app(sort(8), "$word.add", vec![byte.clone()]),
        app(sort(8), "$word.ult", vec![byte.clone(), byte.clone()]),
        operation("$word.sub", byte.clone(), literal(16, 0)),
        operation("$word.mul", byte.clone(), byte.clone()),
    ] {
        reject(eq(byte.clone(), malformed));
    }
    let x = local(8, "x");
    let sum = operation("$word.add", x.clone(), literal(8, 256));
    reject(eq(operation("$word.sub", sum, literal(8, 256)), x));
    let claim = predicate_goal("$word.ult", byte.clone(), byte.clone());
    let fake_false = Term::new(sort(8), Kind::False);
    reject(Term::new(BOOL, Kind::Imp(claim, fake_false)));
    reject(predicate_goal("$word.ult", byte, literal(16, 1)));
}

#[test]
fn byte_values_agree_with_rusts_wrapping_and_overflow_operations() {
    let zero = literal(8, 0);
    let domain = Domain::for_operands(&zero, &zero).unwrap();
    for a in u8::MIN..=u8::MAX {
        for b in u8::MIN..=u8::MAX {
            let (ua, ub) = (u64::from(a), u64::from(b));
            let (sa, sb) = (a as i8, b as i8);
            for (op, actual) in [
                ("$word.uaddo", a.overflowing_add(b).1),
                ("$word.usubo", a.overflowing_sub(b).1),
                ("$word.saddo", sa.overflowing_add(sb).1),
                ("$word.ssubo", sa.overflowing_sub(sb).1),
                ("$word.ult", a < b),
                ("$word.ule", a <= b),
                ("$word.slt", sa < sb),
                ("$word.sle", sa <= sb),
            ] {
                assert_eq!(
                    domain.predicate(op, ua, ub).unwrap(),
                    actual,
                    "{op} {a} {b}"
                );
            }
            assert_eq!(
                domain.wrap(Operation::Add, ua, ub),
                u64::from(a.wrapping_add(b))
            );
            assert_eq!(
                domain.wrap(Operation::Sub, ua, ub),
                u64::from(a.wrapping_sub(b))
            );
        }
    }
}

#[test]
fn shared_occurrences_and_subsequent_checks_consume_the_same_budget() {
    let x = local(8, "x");
    let one = literal(8, 1);
    let sum = operation("$word.add", x.clone(), one.clone());
    let goal = Term::eq(operation("$word.sub", sum, one), x);
    let mut work = Budget::new();
    let initial = work.remaining();
    check(&mut work, &goal).unwrap();
    let debit = initial - work.remaining();
    let mut limited = Budget::limited(2 * debit - 1);
    check(&mut limited, &goal).unwrap();
    assert!(matches!(check(&mut limited, &goal), Err(Failure::Limit)));

    let mut shared = literal(8, 0);
    for _ in 0..12 {
        shared = operation("$word.add", shared.clone(), shared);
    }
    let oversized = Term::eq(shared, literal(8, 0));
    assert!(matches!(
        check(&mut Budget::new(), &oversized),
        Err(Failure::Limit)
    ));
    let mut deep = literal(8, 0);
    for _ in 0..130 {
        deep = operation("$word.add", deep, literal(8, 0));
    }
    let nested = Term::eq(deep, literal(8, 0));
    assert!(matches!(
        check(&mut Budget::new(), &nested),
        Err(Failure::Limit)
    ));
}
