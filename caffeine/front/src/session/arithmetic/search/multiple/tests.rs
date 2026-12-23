use super::*;
use crate::{parser, session::arithmetic::source::source_rows};
use caffeine_kernel::{check, close_cases};

const TARGET: &str = "spec demo(x: Int, y: Int) {
    step: x = y + 1
    show x*x = y*y + 2*y + 1
}
proof demo { close }";

fn prepared(source: &str) -> (parser::Document, Obligation) {
    let doc = parser::parse(source).unwrap();
    assert!(check(&doc.decls, None).is_err(), "{source}");
    let goal = close_cases(&doc.decls, "demo").unwrap().remove(0).goal;
    (doc, goal)
}

fn replay(source: &str, reference: &str) -> Proof {
    let (doc, goal) = prepared(source);
    prove(&goal, &source_rows(&goal), "working1", &mut |lines| {
        assert!(lines[0].contains(&format!(" by scale {reference} ")));
        let edited = parser::insert(source, &doc.slots[0], lines);
        let parsed = parser::parse(&edited).unwrap_or_else(|e| panic!("{edited}\n{e:?}"));
        check(&parsed.decls, None).unwrap_or_else(|e| panic!("{edited}\n{e:?}"));
        true
    })
    .expect("exact multiple should replay")
}

#[test]
fn the_exact_equality_and_an_opaque_definition_use_replay() {
    let named = replay(TARGET, "step");
    assert!(named[0].ends_with("by scale step (1 + x + y)"));

    let reverse = replay(
        "spec demo(x: Int, y: Int) {
    even: 2*x + 2*y = 0
    show -2*x*x - 2*x*y + 2*x + 2*y = 0
}
proof demo { close }",
        "even",
    );
    assert!(reverse[0].ends_with("by scale even (1 + -1 * x)"));

    let source = "function double(Int) -> Int
spec double_eq(x: Int) { double(x) = x + x }
defined double by double_eq
spec demo(x: Int) { double(x)*double(x) = 4*x*x }
proof demo {
    use double(x)
    close
}";
    let opaque = replay(source, "@1");
    assert!(opaque[0].ends_with("by scale @1 (double(x) + 2 * x)"));

    let missing = source.replace("    use double(x)\n", "");
    let (_, goal) = prepared(&missing);
    assert!(
        prove(&goal, &source_rows(&goal), "working1", &mut |_| {
            panic!("an invisible definition must not yield a candidate")
        })
        .is_none()
    );
}

#[test]
fn nonzero_remainders_inexact_coefficients_and_goal_rows_are_rejected() {
    let near = TARGET.replace("2*y + 1", "2*y + 2");
    let (_, goal) = prepared(&near);
    assert!(
        prove(&goal, &source_rows(&goal), "working1", &mut |_| {
            panic!("a nonzero remainder cannot justify a scale")
        })
        .is_none()
    );

    let (_, goal) = prepared(
        "spec demo(x: Int) {
    even: 2*x = 0
    show x = 0
}
proof demo { close }",
    );
    assert!(
        prove(&goal, &source_rows(&goal), "working1", &mut |_| {
            panic!("a fractional multiplier cannot justify a scale")
        })
        .is_none()
    );

    let (_, goal) = prepared(TARGET);
    let mut sources = source_rows(&goal);
    sources[0].name = "@goal".into();
    assert!(
        prove(&goal, &sources, "working1", &mut |_| {
            panic!("the target assumption is outside this search")
        })
        .is_none()
    );
}

#[test]
fn quotient_uses_degree_first_order_and_charges_failed_steps() {
    let a = Polynomial::atom("a".into());
    let z = Polynomial::atom("z".into());
    let mut divisor = a.multiply(&a).unwrap();
    divisor.add_scaled(&z, &1.into()).unwrap();
    assert_eq!(leading(&divisor).unwrap().0, ["a", "a"]);

    let mut expected = a.clone();
    expected.add_scaled(&z, &(-1).into()).unwrap();
    let product = divisor.multiply(&expected).unwrap();
    assert_eq!(quotient(&product, &divisor, &mut 2), Some(expected.clone()));

    let mut steps = 3;
    let mut near = product.clone();
    near.add_term(Vec::new(), 1.into()).unwrap();
    assert!(quotient(&near, &divisor, &mut steps).is_none());
    assert_eq!(steps, 0);
    assert!(quotient(&product, &divisor, &mut steps).is_none());
}

#[test]
fn stops_after_four_rejected_replays() {
    let (_, goal) = prepared(TARGET);
    let source = source_rows(&goal).remove(0);
    let sources = vec![source; 5];
    let mut tries = 0;
    assert!(
        prove(&goal, &sources, "working1", &mut |_| {
            tries += 1;
            false
        })
        .is_none()
    );
    assert_eq!(tries, 4);
}
