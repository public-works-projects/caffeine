use caffeine_front::service::{check_source, termination_source};
use serde_json::{Value, json};

fn check(src: &str) -> Value {
    serde_json::from_str(&check_source(src)).unwrap()
}
fn search(src: &str) -> Value {
    serde_json::from_str(&termination_source(src)).unwrap()
}

const TREES: &str = include_str!("../../examples/mutual.caf");

#[test]
fn two_inductions_need_each_others_conclusions() {
    let reply = check(TREES);
    assert_eq!(reply["checked"], true, "{reply}");
    let group = &reply["groups"][0];
    assert_eq!(group["rows"].as_array().unwrap().len(), 3);
    for row in group["rows"].as_array().unwrap() {
        assert_eq!(row["relations"], json!([["smaller"]]));
    }
    for line in [
        "use treeIdentity(t)",
        "use forestIdentity(r)",
        "use forestIdentity(f)",
    ] {
        let broken = check(&TREES.replace(line, ""));
        assert_eq!(broken["status"], "open", "{broken}");
    }
    let no_measure = TREES
        .replace("    decreases t\n", "")
        .replace("    decreases f\n", "");
    let failure = check(&no_measure);
    assert_eq!(failure["checked"], false);
    for phrase in [
        "treeIdentity",
        "forestIdentity",
        "only on something smaller",
    ] {
        assert!(
            failure["summary"].as_str().unwrap().contains(phrase),
            "{failure}"
        );
    }
    let reply = search(&no_measure);
    assert_eq!(
        reply["groups"][0]["proposal"],
        json!({
            "treeIdentity":"decreases t","forestIdentity":"decreases f"
        }),
        "{reply}"
    );
}

const PAIR: &str = "data N = Z | S(N)
spec fact(n: N) { n = n }
todo fact
spec lemma(n: N) { n = n }
postulate lemma
spec f(n: N) { n = n }
proof f {
    use g(n)
    use lemma(n)
    close
}
spec g(n: N) { n = n }
proof g {
    cases n {
        Z { close }
        S(k) {
            use fact(k)
            use f(k)
            close
        }
    }
}";

#[test]
fn insert_editable_rank_proposal_then_propagate_both_assumptions() {
    let info = search(PAIR);
    let proposal = &info["groups"][0]["proposal"];
    assert_eq!(
        *proposal,
        json!({"f":"decreases n rank 1","g":"decreases n"}),
        "{info}"
    );
    let mut annotated = PAIR.to_string();
    for name in ["f", "g"] {
        let start = format!("proof {name} {{");
        annotated = annotated.replace(
            &start,
            &format!("{start}\n    {}", proposal[name].as_str().unwrap()),
        );
    }
    let result = check(&annotated);
    assert_eq!(result["checked"], true, "{result}");
    for n in ["f", "g"] {
        assert_eq!(
            result["assumptions"][n],
            json!({"postulates":["lemma"],"todo":["fact"]})
        );
    }
    let bad = check(&annotated.replace("rank 1", "rank 0"));
    assert_eq!(bad["checked"], false);
    assert!(
        bad["summary"]
            .as_str()
            .unwrap()
            .contains("does not decrease"),
        "{bad}"
    );
}

#[test]
fn swapped_arguments_need_a_collection() {
    let open = include_str!("../../examples/swap.open.caf");
    let checked = include_str!("../../examples/swap.caf");
    assert_eq!(check(open)["checked"], false);
    let proposal = search(open);
    assert_eq!(
        proposal["groups"][0]["proposal"]["countdown"],
        "decreases multiset(n, m)"
    );
    assert_eq!(proposal["edited"], checked);
    assert_eq!(proposal["edited_checked"], true);
    let result = check(checked);
    assert_eq!(result["checked"], true, "{result}");
    assert_eq!(result["specs"][0]["postulates"], json!(["stop", "turn"]));
    let missing = checked.replace("            use countdown(m, k)\n", "");
    assert_eq!(check(&missing)["status"], "open");
}

#[test]
fn partial_specs_report_missing_constructors_without_filling_them_in() {
    let src = "data List = nil | cons(Int, List)
function head(List) -> Int
spec head_cons(x: Int, t: List) { head(cons(x, t)) = x }
defined head by head_cons
spec unsupported { head(nil) = 0 }
proof unsupported { close }";
    let reply = check(src);
    assert_eq!(reply["status"], "open", "{reply}");
    assert_eq!(
        reply["partial_definitions"],
        json!([{"name":"head","missing":["nil"]}])
    );
    assert!(
        reply["warnings"][0]
            .as_str()
            .unwrap()
            .contains("unspecified")
    );
}

#[test]
fn collect_edits_across_members_before_checking_the_whole_group() {
    use caffeine_front::service::suggest_source;
    let source = TREES.replace("            close\n", "");
    let reply: Value =
        serde_json::from_str(&suggest_source(&source, |_| panic!("no search needed"))).unwrap();
    assert_eq!(reply["checked"], false, "{reply}");
    let cases = reply["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 4);
    assert!(cases.iter().all(|c| c["checked"] == false));
    let proposal = reply["proposal"].as_str().expect("a joint proposal");
    assert_eq!(check(proposal)["checked"], true);
    let broken = source.replace("use treeIdentity(t)", "");
    let invalid: Value =
        serde_json::from_str(&suggest_source(&broken, |_| Err("no evidence".into()))).unwrap();
    assert_eq!(invalid["checked"], false);
    assert!(invalid["proposal"].is_null());
}
