//! A claim `A implies B` supposes A. So a line proved under A may be cited
//! for it, also when the block that holds the line is finished.
use caffeine_steps::check_source;
use serde_json::Value;

const RULES: &str = "predicate F predicate H predicate G predicate R
    postulate spec hf { H implies F }
    postulate spec hg { H iff G }
    postulate spec r { R }";

fn check(goal: &str, proof: &str) -> Value {
    let source = format!("{RULES} spec t {{ {goal} }} proof t {{ {proof}\nclose }}");
    let offset = source.rfind("close").unwrap();
    serde_json::from_str(&check_source(&source, offset)).unwrap()
}

#[test]
fn the_line_of_a_finished_block_gives_its_implication() {
    for block in ["if H { F by hf }", "cases { H { F by hf } }"] {
        let reply = check("H implies F", &format!("{block}\nH implies F by F"));
        assert_eq!(reply["checked"], true, "{reply}");
        let row = reply["scope"]["tree"]["facts"].as_array().unwrap();
        let row = row.last().unwrap();
        assert_eq!(row["formula"], "H implies F");
        assert_eq!(row["scope"], 0);
        assert_eq!(row["support"], serde_json::json!([]));
    }
}

#[test]
fn the_claim_must_suppose_all_that_the_line_needs() {
    for claim in ["F", "G implies F", "R implies F"] {
        let reply = check("R", &format!("if H {{ F by hf }}\n{claim} by F"));
        assert_eq!(reply["checked"], false, "{claim}: {reply}");
    }
}

#[test]
fn a_known_or_true_claim_still_warns_that_the_split_is_idle() {
    for (claim, first) in [("R", "R by r"), ("R or not R", ""), ("R or F", "R by r")] {
        let proof = format!("{first}\nif H {{ }} else {{ }}\n{claim} by lem(H)");
        let reply = check("R or not R", &proof);
        assert_eq!(reply["checked"], true, "{claim}: {reply}");
        assert!(reply.to_string().contains("vacuous_cover"), "{reply}");
    }
}

#[test]
fn one_supposition_written_twice_is_no_split() {
    for reason in ["H", "H or H"] {
        let proof = format!("R by r\nassume H or H\nR by {reason}");
        let reply = check("(H or H) implies R", &proof);
        assert_eq!(reply["checked"], false, "{reason}: {reply}");
    }
}
