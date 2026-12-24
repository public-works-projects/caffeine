use super::*;
use serde_json::Value;

fn parse(text: &str) -> Formula<'_> {
    let mut read = Reader::new(text).ok().expect("lex formula");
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
        "(A() iff B()) or C()",
        "iff(A(), iff(B(), C()))",
    ] {
        let formula = parse(text);
        let display = formula.to_string();
        assert!(parse(&display) == formula, "{text} -> {display}");
    }
}

#[test]
fn relation_chains_and_implications_inside_iff_need_rejection() {
    for text in [
        "A() iff B() iff C()",
        "A() iff B() implies C()",
        "A() implies B() iff C()",
        "(A() implies B()) iff C()",
        "A() iff (B() implies C())",
        "iff(A(), (B() implies C()) or D())",
    ] {
        let mut read = Reader::new(text).ok().unwrap();
        let error = read.formula(0).err().expect(text);
        assert_eq!(error.status, "unsupported");
    }
    for bad in ["iff(A())", "iff(A(), B(), C())", "iff(A(),)", "A() iff"] {
        let mut read = Reader::new(bad).ok().unwrap();
        assert!(read.formula(0).is_err(), "{bad}");
    }
}

#[test]
fn prefix_iff_obeys_formula_depth_limit_and_keyword_highlighting() {
    let nested = format!("{}B(){}", "iff(A(), ".repeat(40), ")".repeat(40));
    let mut read = Reader::new(&nested).ok().unwrap();
    assert_eq!(read.formula(0).err().unwrap().status, "unsupported");

    let source = "predicate α()\npredicate β()\nspec x { α() iff iff(β(), α()) }";
    let tokens: Value = serde_json::from_str(&crate::tokens_json(source)).unwrap();
    let last_line = source.lines().last().unwrap().chars().collect::<Vec<_>>();
    let count = tokens["tokens"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|tok| {
            let start = tok["start"].as_u64().unwrap() as usize;
            tok["line"] == 2
                && tok["kind"] == "keyword"
                && last_line.get(start..start + 3) == Some(&['i', 'f', 'f'])
        })
        .count();
    assert_eq!(count, 2);
}

#[test]
fn exact_iff_fact_typechecks_and_both_operands_are_checked() {
    let source = "sort A\npredicate P(A)\npredicate Q(A)\n\
        spec identity(x: A) { (P(x) iff Q(x)) implies iff(P(x), Q(x)) }\n\
        proof identity { assume P(x) iff Q(x)\nclose }";
    let report = |src: &str| serde_json::from_str::<Value>(&crate::check_source(src, 0)).unwrap();
    assert_eq!(report(source)["status"], "checked");
    for bad in [
        source.replace("P(x) iff", "x iff"),
        source.replace("iff(P(x), Q(x))", "iff(P(x), x)"),
    ] {
        assert_eq!(report(&bad)["status"], "invalid");
    }
}
