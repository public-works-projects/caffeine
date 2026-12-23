use super::*;
use crate::core::arithmetic::{Checker, Rule};

const CONVENTIONS: [Convention; 3] = [Convention::Euclid, Convention::Floor, Convention::Trunc];

fn local(name: &str) -> Term {
    Term::new(INT, Kind::Local(name.into()))
}

fn term(head: &str, n: &Term, d: &Term) -> Term {
    binary(INT, head, n.clone(), d.clone())
}

fn run(
    c: Convention,
    law: DivisionLaw,
    n: &Term,
    d: &Term,
    guard: Option<&Term>,
    target: &Term,
) -> Result<()> {
    Checker::default().check(target, Rule::Division(c, &law, n, d, guard))
}

#[test]
fn identity_needs_no_guard_and_zero_laws_accept_whole_equalities() {
    let n = local("n");
    let d = local("d");
    let zero = literal("0");
    let guard = Term::eq(zero.clone(), d.clone());
    for c in CONVENTIONS {
        let q = term(c.quotient(), &n, &d);
        let r = term(c.remainder(), &n, &d);
        let product = binary(INT, "$int.mul", q.clone(), d.clone());
        let identity = Term::eq(n.clone(), binary(INT, "$int.add", product, r.clone()));
        run(c, DivisionLaw::Identity, &n, &d, None, &identity).unwrap();
        run(c, DivisionLaw::Identity, &n, &d, Some(&guard), &identity).unwrap();
        for (law, symbolic, literal) in [
            (
                DivisionLaw::ZeroQuotient,
                Term::eq(q, zero.clone()),
                Term::eq(term(c.quotient(), &n, &zero), zero.clone()),
            ),
            (
                DivisionLaw::ZeroRemainder,
                Term::eq(r, n.clone()),
                Term::eq(n.clone(), term(c.remainder(), &n, &zero)),
            ),
        ] {
            run(c, law.clone(), &n, &zero, None, &literal).unwrap();
            assert!(run(c, law.clone(), &n, &d, None, &symbolic).is_err());
            run(c, law.clone(), &n, &d, Some(&guard), &symbolic).unwrap();
            let reversed = Term::eq(d.clone(), zero.clone());
            run(c, law, &n, &d, Some(&reversed), &symbolic).unwrap();
        }
    }
}

#[test]
fn zero_guards_do_not_match_polynomial_proxies_disequalities_or_other_terms() {
    let n = local("n");
    let d = local("d");
    let zero = literal("0");
    let result = Term::eq(division(&n, &d), zero.clone());
    let other = Term::eq(local("other"), zero.clone());
    let exact = Term::eq(d.clone(), zero.clone());
    for guard in [
        other.clone(),
        Term::negate(exact.clone()),
        Term::disj(exact, other),
        Term::eq(
            binary(INT, "$int.add", d.clone(), zero.clone()),
            zero.clone(),
        ),
        binary(BOOL, "$int.le", d.clone(), zero.clone()),
    ] {
        assert!(
            run(
                Convention::Euclid,
                DivisionLaw::ZeroQuotient,
                &n,
                &d,
                Some(&guard),
                &result
            )
            .is_err()
        );
    }
    let unguarded = Term::eq(division(&n, &literal("1")), zero);
    assert!(
        run(
            Convention::Euclid,
            DivisionLaw::ZeroQuotient,
            &n,
            &literal("1"),
            None,
            &unguarded
        )
        .is_err()
    );
}

#[test]
fn zero_pair_checks_both_literal_witnesses_and_never_supplies_remainder_bounds() {
    let zero = literal("0");
    let n = literal("-17");
    for c in CONVENTIONS {
        let q = Term::eq(term(c.quotient(), &n, &zero), zero.clone());
        let r = term(c.remainder(), &n, &zero);
        let remainder = Term::eq(r.clone(), n.clone());
        for (right, wrong, conclusion) in [
            (
                DivisionLaw::Quotient("0".into(), "-17".into()),
                DivisionLaw::Quotient("0".into(), "17".into()),
                q,
            ),
            (
                DivisionLaw::Remainder("0".into(), "-17".into()),
                DivisionLaw::Remainder("1".into(), "-17".into()),
                remainder,
            ),
        ] {
            run(c, right, &n, &zero, None, &conclusion).unwrap();
            assert!(run(c, wrong, &n, &zero, None, &conclusion).is_err());
        }
        let zero_guard = Term::eq(zero.clone(), zero.clone());
        for (law, conclusion) in [
            (
                DivisionLaw::Lower,
                binary(BOOL, "$int.le", zero.clone(), r.clone()),
            ),
            (DivisionLaw::Upper, binary(BOOL, "$int.lt", r, zero.clone())),
        ] {
            assert!(run(c, law.clone(), &n, &zero, None, &conclusion).is_err());
            assert!(run(c, law, &n, &zero, Some(&zero_guard), &conclusion).is_err());
        }
    }
}
