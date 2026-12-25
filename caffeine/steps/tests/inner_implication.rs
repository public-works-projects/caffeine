//! An implication may stand wherever a condition does, and means there
//! what its `or` spelling means.
use caffeine_steps::check_source;
use serde_json::Value;

fn status(rules: &str, goal: &str, proof: &str) -> String {
    let source = format!(
        "predicate P\npredicate Q\npredicate R\n{rules}\nspec t {{ {goal} }}\nproof t {{\n{proof}\nclose\n}}"
    );
    let reply: Value = serde_json::from_str(&check_source(&source, 0)).unwrap();
    reply["status"].as_str().unwrap().to_owned()
}

// Both spellings of P implies Q, in the rules, the goal and the proof.
fn both(rules: &str, goal: &str, proof: &str) -> [String; 2] {
    ["(P implies Q)", "(not P or Q)"].map(|inner| {
        let fill = |text: &str| text.replace("{}", inner);
        status(&fill(rules), &fill(goal), &fill(proof))
    })
}

const JOY: &str = "postulate spec joy { {} implies R }\n";

#[test]
fn a_rule_may_take_an_implication() {
    let rules = format!("{JOY}postulate spec habit {{ P implies Q }}");
    let known = "P implies Q by habit\nR by joy";
    assert_eq!(both(&rules, "R", known), ["checked"; 2]);
    assert_eq!(both(JOY, "R", "R by joy"), ["open"; 2]);
    // One side of the inner implication is enough, its converse is not.
    let side = format!("{JOY}postulate spec q {{ Q }}");
    assert_eq!(both(&side, "R", "Q by q\nR by joy"), ["checked"; 2]);
    let side = format!("{JOY}postulate spec p {{ P }}");
    assert_eq!(both(&side, "R", "P by p\nR by joy"), ["open"; 2]);
}

#[test]
fn an_implication_may_be_a_heading_or_a_supposition() {
    for proof in ["if {} { R by joy }", "assume {}\nR by joy"] {
        assert_eq!(both(JOY, "{} implies R", proof), ["checked"; 2], "{proof}");
    }
    let bare = "assume P implies Q\nR by joy";
    let joy = JOY.replace("{}", "(P implies Q)");
    assert_eq!(status(&joy, "(P implies Q) implies R", bare), "checked");
    // The supposition is spelled as the goal spells it.
    assert_ne!(status(&joy, "(not P or Q) implies R", bare), "checked");
}

#[test]
fn the_sides_of_an_iff_may_be_implications() {
    let goal = "(P implies Q) iff (not Q implies not P)";
    let there = "if P implies Q { not Q implies not P by P implies Q }";
    let back = "if not Q implies not P { P implies Q by not Q implies not P }";
    assert_eq!(status("", goal, &format!("{there}\n{back}")), "checked");
    let wrong = "(P implies Q) iff (Q implies P)";
    assert_ne!(status("", wrong, ""), "checked");
}
