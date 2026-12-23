use caffeine_front::service::{check_source, termination_source};
use serde_json::{Value, json};

const MUTUAL: &str = include_str!("../../examples/mutual.caf");
const EVAL_AGREE: &str = include_str!("../../examples/evalAgree.caf");
const LEGACY_AGREEMENT: &str = include_str!("fixtures/eval_agree_induction.caf");

fn reply(source: &str) -> Value {
    serde_json::from_str(&termination_source(source)).unwrap()
}

fn mutual_without_measures() -> String {
    MUTUAL
        .replace("    decreases t\n", "")
        .replace("    decreases f\n", "")
}

#[test]
fn returns_the_exact_full_source_for_a_mutual_proposal() {
    let response = reply(&mutual_without_measures());
    let group = &response["groups"][0];
    assert_eq!(
        group["proposal"],
        json!({"treeIdentity":"decreases t","forestIdentity":"decreases f"})
    );
    assert_eq!(group["checked"], false);
    assert_eq!(group["proposal_source"], MUTUAL);
    assert_eq!(response["edited"], MUTUAL);
    assert_eq!(response["edited_checked"], true);
    assert_eq!(response["edited_status"], "checked");
}

#[test]
fn checked_structural_proofs_have_diagnostics_and_no_redundant_edits() {
    for source in [
        EVAL_AGREE.to_owned(),
        format!("{EVAL_AGREE}\nspec later {{ false }}\nproof later {{ close }}\n"),
        LEGACY_AGREEMENT.to_owned(),
        format!("{LEGACY_AGREEMENT}\nspec later {{ false }}\nproof later {{ close }}\n"),
    ] {
        let response = reply(&source);
        let group = &response["groups"][0];
        assert_eq!(group["checked"], true, "{response}");
        assert!(!group["rows"].as_array().unwrap().is_empty());
        assert!(group["proposal"].is_null());
        assert!(group["proposal_source"].is_null());
        assert!(response["edited"].is_null());
        assert!(response["edited_status"].is_null());
        assert!(response["edited_checked"].is_null());
    }
}

#[test]
fn edits_the_parsed_proof_sites_with_inline_bodies_and_crlf() {
    let source = "data N = Z | S(N)
proof f { use g(n)
close }
spec f(n: N) { n = n }
spec g(n: N) { n = n }
proof g {
    decreases n rank 1 // retain λ
    match n {
        Z { close }
        S(k) {
            use f(k)
            close
        }
    }
}
"
    .replace('\n', "\r\n");
    let expected = source
        .replace(
            "proof f { use",
            "proof f { \r\n    decreases n rank 1\r\nuse",
        )
        .replace("decreases n rank 1 // retain λ", "decreases n // retain λ");
    let response = reply(&source);
    assert_eq!(
        response["groups"][0]["proposal_source"], expected,
        "{response}"
    );
    assert_eq!(response["edited"], expected);
    assert_eq!(response["edited_checked"], true, "{response}");

    let annotated = source.replace(
        "decreases n rank 1",
        "decreases n // why λ\r\n        rank 1",
    );
    let with_comment = expected.replace(
        "decreases n // retain",
        "// why λ\r\n    decreases n // retain",
    );
    let response = reply(&annotated);
    assert_eq!(response["edited"], with_comment);
    assert_eq!(response["edited_checked"], true);
}

#[test]
fn a_valid_edit_can_leave_the_document_open() {
    let tail = "\nspec later { false }\nproof later { close }\n";
    let response = reply(&format!("{}{tail}", mutual_without_measures()));
    assert_eq!(response["edited"], format!("{MUTUAL}{tail}"));
    assert_eq!(response["edited_checked"], false);
    let checked: Value =
        serde_json::from_str(&check_source(response["edited"].as_str().unwrap())).unwrap();
    assert_eq!(response["edited_status"], checked["status"]);
    assert_eq!(response["edited_status"], "open");
}
