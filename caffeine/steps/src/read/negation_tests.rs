use super::*;
use crate::check::Signature;
use serde_json::Value;
use std::collections::BTreeMap;

fn formula(text: &str) -> Formula<'_> {
    let mut reader = Reader::new(text).ok().unwrap();
    reader.heads.extend([("P", 0), ("Q", 0), ("R", 0)]);
    let formula = reader.formula(0).ok().expect(text);
    assert_eq!(reader.current(), "", "{text}");
    formula
}

#[test]
fn negation_binds_one_atom_or_one_group() {
    let loose = formula("not P() and Q()");
    let grouped = formula("not (P() and Q())");
    assert!(matches!(loose, Formula::And(..)));
    assert!(matches!(grouped, Formula::Not(..)));
    assert!(loose != grouped);
    for text in [
        "not not P()",
        "not (P() or Q())",
        "not (P() iff Q())",
        "not (P() implies Q())",
        "not (P() and (Q() and R()))",
        "not x = y",
        "not P() implies false",
        "false iff not Q()",
        "not false",
    ] {
        let ast = formula(text);
        let display = ast.to_string();
        assert_eq!(display, text.replace("()", ""));
        assert!(formula(&display) == ast);
    }
}

#[test]
fn local_formula_citations_keep_the_authored_shape() {
    for (result, reason) in [
        ("not P()", "not (P() or Q())"),
        ("not P() or Q()", "P() implies Q()"),
        ("Q() implies false", "not Q()"),
        ("false", "P() and Q()"),
    ] {
        let text = format!("{result} by {reason}");
        let mut reader = Reader::new(&text).ok().unwrap();
        let Line::By(actual, cited, _) = reader.line().ok().unwrap() else {
            panic!("expected proof line {text}");
        };
        assert!(actual == formula(result));
        assert!(cited == formula(reason));
        assert_eq!(reader.current(), "");
    }
}

#[test]
fn only_well_sorted_formulas_can_be_negated_and_false_has_no_term_rank() {
    let mut signature = Signature::default();
    assert!(signature.sort("A", 0..0).is_ok());
    assert!(signature.symbol("t", vec![], Some("A"), 0..0).is_ok());
    assert!(signature.symbol("P", vec!["A"], None, 0..0).is_ok());
    for valid in [
        "false",
        "not false",
        "not P(t())",
        "not t() = t()",
        "not (P(t()) implies false) iff false",
    ] {
        assert!(signature.formula(&formula(valid), &[], &(0..0)).is_ok());
    }
    for bad in ["not t()", "not unknown(t())", "not P()"] {
        let error = signature
            .formula(&formula(bad), &[], &(0..0))
            .err()
            .unwrap();
        assert_eq!(error.status, "invalid", "{bad}");
    }
    for bad in ["P(false)", "P(not t())", "false()"] {
        let mut reader = Reader::new(bad).ok().unwrap();
        let incomplete = reader.formula(0).is_err() || reader.current() != "";
        assert!(incomplete, "{bad}");
    }
}

#[test]
fn negative_instances_charge_the_new_nodes() {
    let ast = formula("not P(x) implies false");
    let actual = Term {
        name: "y",
        args: None,
        short: None,
    };
    let args = BTreeMap::from([("x", &actual)]);
    let mut fuel = 4;
    let instance = ast.instantiate(&args, &mut fuel, &(0..0)).ok().unwrap();
    assert_eq!(instance.to_string(), "not P(y) implies false");
    assert_eq!(fuel, 0);
    let error = ast.instantiate(&args, &mut 3, &(0..0)).err().unwrap();
    assert_eq!(error.status, "unsupported");
}

#[test]
fn prefix_nesting_is_bounded_and_keyword_spans_use_scalars() {
    let nested = |n: usize| format!("{}false", "not ".repeat(n));
    let allowed = nested(39);
    assert_eq!(formula(&allowed).to_string(), allowed);
    let banned = nested(40);
    let mut reader = Reader::new(&banned).ok().unwrap();
    assert_eq!(reader.formula(0).err().unwrap().status, "unsupported");

    let source = "predicate α()\nspec β { α() implies not false }";
    let report: Value = serde_json::from_str(&crate::tokens_json(source)).unwrap();
    let tokens = report["tokens"].as_array().unwrap();
    let kind = |word: &str| {
        let line = source.lines().last().unwrap();
        let start = line[..line.find(word).unwrap()].chars().count();
        tokens
            .iter()
            .find(|tok| tok["line"] == 1 && tok["start"] == start)
            .unwrap()["kind"]
            .as_str()
            .unwrap()
    };
    assert_eq!(kind("not"), "keyword");
    assert_eq!(kind("false"), "boolean");
}
