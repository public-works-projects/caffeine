use super::*;

fn bound(index: usize) -> Term {
    Term::new(BOOL, Kind::Bound(index))
}

fn binder(body: Term) -> Term {
    Term::new(BOOL, Kind::Forall(BOOL.into(), body))
}

#[test]
fn opening_preserves_inner_and_ambient_references_on_both_sides() {
    // Work under one ambient Bool binder, omitted from these open subterms.
    let subject = binder(binder(Term::eq(bound(0), Term::imp(bound(1), bound(2)))));
    let replacement = binder(Term::eq(bound(0), bound(1)));
    let lifted = binder(Term::eq(bound(0), bound(2)));
    let expected = binder(Term::eq(bound(0), Term::imp(lifted, bound(1))));
    assert_eq!(subject.instantiate(&replacement), expected);
}

#[test]
fn abstraction_shifts_ambient_but_preserves_inner_references() {
    let local = Term::new(BOOL, Kind::Local("x".into()));
    let body = binder(Term::eq(bound(0), Term::eq(bound(1), local)));
    let param = Param {
        name: "x".into(),
        sort: BOOL.into(),
    };
    let expected = binder(binder(Term::eq(bound(0), Term::eq(bound(2), bound(1)))));
    assert_eq!(Term::forall(&param, body), expected);
}
