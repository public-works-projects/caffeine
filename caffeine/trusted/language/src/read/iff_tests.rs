use super::*;

fn parse(text: &str) -> Formula<'_, Word<'_>> {
    let mut read = Reader::new(text).ok().expect("lex formula");
    read.heads
        .extend([("A", 0), ("B", 0), ("C", 0), ("D", 0), ("E", 0), ("F", 0)]);
    let formula = read.formula(0).ok().expect("parse formula");
    assert_eq!(read.current(), "", "{text}");
    formula
}

#[test]
fn infix_and_prefix_share_one_ordered_formula() {
    let infix = parse("A() and B() iff C() or D()");
    assert!(infix == parse("iff(A() and B(), C() or D())"));
    assert!(infix != parse("C() or D() iff A() and B()"));
    assert!(matches!(&infix, Formula::Iff(l, r)
        if matches!(l.as_ref(), Formula::And(_)) && matches!(r.as_ref(), Formula::Or(_))));
}

#[test]
fn rendering_keeps_relation_grouping() {
    for text in [
        "(A() iff B()) iff C()",
        "A() iff (B() iff C())",
        "(A() iff B()) implies C()",
        "A() implies (B() iff C())",
        "A() and (B() iff C())",
        "(A() implies B()) implies C()",
        "((A() implies B()) implies C()) implies D()",
        "A() implies (B() implies C()) implies D()",
        "(A() implies B()) iff C()",
        "A() iff (B() implies C())",
        "iff(A(), (B() implies C()) or D())",
        "not (A() implies B()) and (C() implies D())",
        "(A() iff B()) or C()",
        "iff(A(), iff(B(), C()))",
    ] {
        let formula = parse(text);
        let display = formula.to_string();
        assert!(parse(&display) == formula, "{text} -> {display}");
    }
}

#[test]
fn relation_chains_with_iff_need_parentheses() {
    for text in [
        "A() iff B() iff C()",
        "A() iff B() implies C()",
        "A() implies B() iff C()",
    ] {
        let mut read = Reader::new(text).ok().unwrap();
        let error = read.formula(0).err().expect(text);
        assert_eq!(error.status, "unsupported");
        assert!(error.message.starts_with("Group one side in parentheses"));
    }
    for bad in ["iff(A())", "iff(A(), B(), C())", "iff(A(),)", "A() iff"] {
        let mut read = Reader::new(bad).ok().unwrap();
        assert!(read.formula(0).is_err(), "{bad}");
    }
}

#[test]
fn prefix_iff_obeys_formula_depth_limit() {
    let nested = format!("{}B(){}", "iff(A(), ".repeat(40), ")".repeat(40));
    let mut read = Reader::new(&nested).ok().unwrap();
    assert_eq!(read.formula(0).err().unwrap().status, "unsupported");
}

#[test]
fn implication_chains_fold_right_and_preserve_the_tail_range() {
    let text = "A() or B() implies C() and D() implies not E() implies F()";
    let formula = parse(text);
    assert!(formula == parse("A() or B() implies (C() and D() implies (not E() implies F()))"));
    assert!(parse(&formula.to_string()) == formula);
    let source = format!("spec chain {{ ({text}) }}");
    let (spec, _) = Reader::new(&source).ok().unwrap().spec(0).ok().unwrap();
    assert_eq!(&source[spec.head_span], "A() or B()");
    assert_eq!(
        &source[spec.conclusion_span],
        "C() and D() implies not E() implies F()"
    );
    for bad in [
        "A() implies B() implies C() iff D()",
        "A() iff B() implies C() implies D()",
        "A() implies B() implies",
    ] {
        assert!(Reader::new(bad).ok().unwrap().formula(0).is_err(), "{bad}");
    }
}

#[test]
fn implication_chains_respect_the_explicit_nesting_budget() {
    for n in [40, 41] {
        let text = format!("{}A()", "A() implies ".repeat(n));
        let mut reader = Reader::new(&text).ok().unwrap();
        if n == 40 {
            let f = reader.formula(0).ok().unwrap();
            assert!(parse(&f.to_string()) == f);
        } else {
            assert_eq!(reader.formula(0).err().unwrap().status, "unsupported");
        }
    }
}

#[test]
fn intermediate_operands_include_their_implicit_group_in_the_depth_limit() {
    for n in [38, 39] {
        let middle = format!("{}B()", "not ".repeat(n));
        for text in [
            format!("A() implies {middle} implies C()"),
            format!("A() implies ({middle} implies C())"),
        ] {
            let mut reader = Reader::new(&text).ok().unwrap();
            if n == 38 {
                let f = reader.formula(0).ok().unwrap();
                assert!(parse(&f.to_string()) == f);
            } else {
                assert_eq!(reader.formula(0).err().unwrap().status, "unsupported");
            }
        }
    }
}
