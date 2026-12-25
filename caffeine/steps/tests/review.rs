#![forbid(unsafe_code)]
//! Cases from an adversarial review of the judging core. R-STEPS-28, 33.

use caffeine_steps::check_source;
use serde_json::Value;

fn check(src: &str) -> Value {
    serde_json::from_str(&check_source(src, src.rfind("close").unwrap())).unwrap()
}

fn checked(src: &str) {
    let reply = check(src);
    assert_eq!(reply["checked"], true, "{src}\n{reply}");
}

fn refused(src: &str, message: &str) {
    let reply = check(src);
    assert_eq!(reply["checked"], false, "{src}");
    let found = reply["error"]["message"].as_str().unwrap_or("none");
    assert!(found.contains(message), "{src}\n{reply}");
}

// A proof may use what is proved further down, but not lean on itself.
#[test]
fn a_proof_cannot_rest_on_itself_through_a_later_one() {
    let head = "predicate A\nspec t { A }\nspec u { A }\n";
    let missing = "No earlier postulate or completed proof";
    refused(&format!("{head}proof t {{\n A by t\n close\n}}"), missing);
    refused(
        &format!("{head}proof t {{\n A by u\n close\n}}\nproof u {{\n A by t\n close\n}}"),
        "`t` and `u` use each other",
    );
    refused(
        "sort S
        function a -> S
        predicate P(S)
        postulate spec r { P(a) }
        spec t(a : S) { P(a) }
        proof t { P(a) by r
        close }",
        "already in use",
    );
}

// The refused line writes letters inside its brace. The next block has the
// same depth, and its line is false.
#[test]
fn a_refused_line_does_not_reach_the_next_block() {
    let with = |first: &str| {
        format!(
            "predicate A\npredicate B\npostulate spec r {{ A }}
            spec t {{ (A iff not B) implies B }}
            proof t {{
             if not A {{ {first}
             }}
             if A iff not B {{
              B by r
             }}
             close
            }}"
        )
    };
    refused(&with("\n unpack A iff B"), "First establish A iff B");
    refused(
        &with(""),
        "r concludes A. The available facts do not establish B here.",
    );
}

// The irrelevant pairs may come first, last, or in an unused row.
#[test]
fn irrelevant_alternatives_do_not_use_up_the_cuts() {
    let idle: Vec<_> = (0..8).map(|i| format!("(X{i} and Y{i})")).collect();
    let real = ["(A and B)", "(C and D)"].map(String::from);
    let names: String = (0..8)
        .map(|i| format!("predicate X{i}\npredicate Y{i}\n"))
        .collect();
    let orders = [[&real[..], &idle].concat(), [&idle[..], &real].concat()];
    let unused = format!("({}) or not X0", idle.join(" or "));
    for goal in orders.map(|parts| parts.join(" or ")) {
        for (rule, row) in [("", ""), ("by u", unused.as_str())] {
            checked(&format!(
                "{names}predicate A\npredicate B\npredicate C\npredicate D
                postulate spec r0 {{ A or C }}
                postulate spec r1 {{ A or D }}
                postulate spec r2 {{ B or C }}
                postulate spec r3 {{ B or D }}
                postulate spec u {{ {unused} }}
                spec t {{ {goal} }}
                proof t {{
                 {row} {rule}
                 A or C by r0
                 A or D by r1
                 B or C by r2
                 B or D by r3
                 {goal} by A or C
                 close
                }}"
            ));
        }
    }
}

#[test]
fn a_chain_of_iff_grows_with_its_length() {
    let links = 30;
    let mut chain = format!("A{links}");
    for i in (0..links).rev() {
        chain = format!("A{i} iff ({chain})");
    }
    let names: String = (0..=links).map(|i| format!("predicate A{i}\n")).collect();
    checked(&format!(
        "{names}predicate Z\npostulate spec r {{ {chain} }}\npostulate spec z {{ Z }}
        spec t {{ Z }}\nproof t {{\n {chain} by r\n Z by z\n close\n}}"
    ));
}

// Every line that states F counts, in either order.
#[test]
fn unrestrict_asks_about_each_line() {
    for lines in ["F by r1\n F by r2", "F by r2\n F by r1"] {
        checked(&format!(
            "predicate B\npredicate F
            postulate spec r1 {{ B implies F }}
            postulate spec r2 {{ F }}
            spec t {{ F }}
            proof t {{
             if B {{
              {lines}
              unrestrict F
             }}
             close
            }}"
        ));
    }
}

#[test]
fn a_block_may_follow_two_sibling_suppositions() {
    checked(
        "predicate A\npredicate B\npredicate Z
        postulate spec r { Z }
        spec t { (A implies Z) and (B implies Z) }
        proof t {
         assume A
         assume B
         if Z {
          Z by r
         }
         Z by r
         close
        }",
    );
}

// `assume` states a row, and `close` forces each goal over the rows.
#[test]
fn close_needs_no_line_for_a_forced_goal() {
    let head = "predicate P\npredicate Q\npredicate R\npostulate spec p { P implies R }
        postulate spec q { not P implies R }\n";
    let proof = |goal: &str, lines: &str| {
        format!("{head}spec t {{ {goal} }}\nproof t {{\n{lines}\nclose\n}}")
    };
    for goal in ["(P and Q) implies (Q and P)", "(P and Q) implies (P and Q)"] {
        checked(&proof(goal, "assume P and Q"));
    }
    checked(&proof("(P or Q) implies (Q or P)", "assume P or Q"));
    // The block lifts R, and that row meets the goal.
    let arms = proof("R", "if P {\n R by p\n} else {\n R by q\n}");
    checked(&arms);
    let goal = &check(&arms)["scope"]["tree"]["goals"][0];
    assert_eq!(goal["witnesses"], serde_json::json!([4]), "{goal}");
    refused(
        &proof("R", "if P {\n R by p\n}"),
        "Still need R before close",
    );
    refused(
        &proof("Q", "if P {\n R by p\n}"),
        "Still need Q before close",
    );
    // A written implication with two like sides is still no licence.
    refused(
        &proof("R", "P implies P by lem(P)\nassume P"),
        "It gives no reason to assume `P`",
    );
}

// Known limits, kept on purpose. A letter put together from its own parts
// is not taken apart again, even where a written row speaks of it. A mark
// that goes from A to B and back still counts.
#[test]
fn the_rule_on_own_parts_and_round_trips_stay_as_documented() {
    let head = "predicate A\npredicate B\npredicate C\npredicate D\npredicate E\npredicate F
        postulate spec r0 { A implies B }
        postulate spec r1 { B implies A }
        postulate spec r2 { A or B }
        postulate spec r3 { A implies C }
        postulate spec r4 { B implies D }
        postulate spec r5 { (C and D) implies E }
        postulate spec r6 { A }
        postulate spec r7 { A iff B }
";
    let rows = "A implies B by r0\n B implies A by r1\n A or B by r2\n A implies C by r3
         B implies D by r4\n (C and D) implies E by r5";
    let own = format!("{head}\nspec t {{ E }}\nproof t {{\n {rows}\n E by A implies B\n close\n}}");
    refused(&own, "do not establish E by A implies B");
    checked(&format!(
        "{head}\nspec u {{ C }}\nproof u {{\n A by r6\n A implies C by r3\n A iff B by r7\n C by A iff B\n close\n}}"
    ));
}
