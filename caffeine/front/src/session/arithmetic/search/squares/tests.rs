use super::*;
use crate::parser::parse;
use caffeine_kernel::{check, close_cases};
use num_bigint::BigInt;

fn document(goal: &str, working: &str) -> String {
    format!(
        "function f(Int) -> Int
spec claim(x: Int, y: Int) {{
    show {goal}
}}
proof claim {{
{working}    close
}}
"
    )
}

fn obligation(source: &str) -> Obligation {
    let parsed = parse(source).unwrap();
    close_cases(&parsed.decls, "claim").unwrap().remove(0).goal
}

#[test]
fn mixed_signs_and_opaque_atoms_generate_exact_squares() {
    for (claim, expected) in [
        ("x*x + y*y >= 2*x*y", "(x - y)"),
        ("x*x + y*y + 2*x*y >= 0", "(x + y)"),
        ("f(x)*f(x) + y*y >= 2*f(x)*y", "(f(x) - y)"),
    ] {
        let goal = obligation(&document(claim, ""));
        let target = as_row(&goal, &goal.goal).unwrap().poly;
        let squares = candidates(&goal);
        assert_eq!(squares.first(), Some(&(target, expected.into())));
        let working = format!("    arith working: {claim} by square {expected}\n");
        let parsed = parse(&document(claim, &working)).unwrap();
        check(&parsed.decls, Some("claim")).unwrap();
    }
}

#[test]
fn preserves_distinct_written_squares_and_factors_in_source() {
    let goal = obligation(&document("x*x + y*y >= 0", ""));
    let squares = candidates(&goal);
    let mut sum = squares[0].0.clone();
    sum.add_scaled(&squares[1].0, &1.into()).unwrap();
    assert_eq!(sum, as_row(&goal, &goal.goal).unwrap().poly);

    let goal = obligation(&document("(x + 1)*(x + 1) + y*y >= 0", ""));
    let factors: Vec<_> = candidates(&goal)
        .into_iter()
        .map(|(_, term)| term)
        .collect();
    assert_eq!(factors, ["y", "(x + 1)", "(x)"]);

    let source = "spec claim(x: Int) {
    impossible: x*x < 0
    show false
}
proof claim {
    close
}";
    let goal = obligation(source);
    assert_eq!(candidates(&goal)[0].1, "x");
}

#[test]
fn normalized_square_monomial_need_not_be_written_as_a_square() {
    let claim = "x*y*y*x >= 0";
    let goal = obligation(&document(claim, ""));
    let target = as_row(&goal, &goal.goal).unwrap().poly;
    assert_eq!(candidates(&goal), [(target, "(x * y)".into())]);
    let working = format!("    arith working: {claim} by square (x * y)\n");
    let parsed = parse(&document(claim, &working)).unwrap();
    check(&parsed.decls, Some("claim")).unwrap();
}

#[test]
fn candidate_square_cannot_justify_a_stronger_bound() {
    let claim = "x*x + y*y >= 2*x*y + 1";
    let goal = obligation(&document(claim, ""));
    let squares = candidates(&goal);
    let [(square, factor), ..] = squares.as_slice() else {
        panic!("missing candidate square");
    };
    assert_ne!(*square, as_row(&goal, &goal.goal).unwrap().poly);
    let working = format!("    arith working: {claim} by square {factor}\n");
    let parsed = parse(&document(claim, &working)).unwrap();
    assert!(check(&parsed.decls, Some("claim")).is_err());
}

#[test]
fn failures_and_duplicates_cannot_bypass_candidate_limits() {
    let mut squares = Squares::default();
    let large = Polynomial::constant(BigInt::from(1) << 255).unwrap();
    for _ in 0..MAX_ATTEMPTS {
        squares.try_factor(|| Some((large.clone(), "overflow".into())));
    }
    squares.try_factor(|| panic!("attempt budget was exceeded"));
    assert!(squares.rows.is_empty());

    let mut squares = Squares::default();
    for index in 0..(MAX_SQUARES + 3) {
        let atom = format!("x{}", index / 2);
        squares.try_factor(|| Some((Polynomial::atom(atom.clone()), atom)));
    }
    for index in squares.rows.len()..MAX_SQUARES {
        let atom = format!("y{index}");
        squares.try_factor(|| Some((Polynomial::atom(atom.clone()), atom)));
    }
    assert_eq!(squares.rows.len(), MAX_SQUARES);
    squares.try_factor(|| panic!("distinct candidate budget was exceeded"));
}

#[test]
fn cancellation_cannot_displace_the_rightmost_square() {
    let extra = "a*a+b*b+c*c+d*d+e*e+t*t+g*g+h*h";
    let claim = format!("{extra}+2*x*x >= {extra}+x*x");
    let text = document(&claim, "").replace(
        "y: Int",
        "a: Int, b: Int, c: Int, d: Int, e: Int, t: Int, g: Int, h: Int",
    );
    let goal = obligation(&text);
    assert_eq!(candidates(&goal)[0].1, "x");
    let parsed = parse(&text).unwrap();
    let answer = crate::session::arithmetic::suggest(&goal, &[], &[], None, |lines| {
        let edited = crate::parser::insert(&text, &parsed.slots[0], lines);
        check(&parse(&edited).unwrap().decls, None).is_ok()
    });
    assert!(answer.is_some());
}
