//! Exercise the linked solver, the host JSON contract and independent replay.
#![forbid(unsafe_code)]
use caffeine_front::service::check_source;
use serde_json::Value;

fn replay(source: &str, expected: &str, queries: usize) {
    let check: Value = serde_json::from_str(&check_source(source)).unwrap();
    assert_eq!(check["status"], "open");
    let reply: Value = serde_json::from_str(&caffeine_worker::suggest_source(source)).unwrap();
    assert_eq!(reply["checked"], false);
    assert_eq!(reply["solver_failed"], false);
    let cases = reply["cases"].as_array().unwrap();
    let observed = cases.iter().filter(|page| page["solver"] != "").count();
    assert_eq!(observed, queries, "{reply}");
    for page in cases.iter().filter(|page| page["solver"] != "") {
        assert_eq!(page["snapshots"].as_array().unwrap().len(), 3);
        assert!(!page["events"].as_array().unwrap().is_empty());
    }
    let proposal = reply["proposal"]
        .as_str()
        .unwrap_or_else(|| panic!("{reply}"));
    if queries == 1 || source == include_str!("../../examples/sign.open.caf") {
        assert_eq!(proposal, expected);
    } else {
        assert_eq!(
            proposal.matches("use ").count(),
            expected.matches("use ").count()
        );
        for state in ["s", "t"] {
            let application = format!("use eval(VarRef(v), {state})");
            assert!(proposal.contains(&application), "{proposal}");
        }
        assert_eq!(
            cases
                .iter()
                .map(|c| c["lines"].as_array().unwrap().len())
                .collect::<Vec<_>>(),
            [4, 2, 8]
        );
    }
    let proof: Value = serde_json::from_str(&check_source(proposal)).unwrap();
    assert_eq!(proof["checked"], true);
    println!("Independently replayed proof after {observed} Z3 call(s)");
}

#[cfg(target_os = "emscripten")]
fn rounded(source: &str, kind: &str) {
    let reply: Value = serde_json::from_str(&caffeine_worker::suggest_source(source)).unwrap();
    assert_eq!(reply["checked"], false);
    let case = &reply["cases"][0];
    let origin = &case["arithmetic_origin"];
    assert_eq!(origin["kind"], "solver", "{reply}");
    let event = case["typed_events"]
        .as_array()
        .unwrap()
        .iter()
        .find(|item| item["index"] == origin["event"])
        .unwrap();
    assert_eq!(event["data"]["kind"], kind);
    if kind == "integer_cut" {
        let hnf = &event["data"]["hnf"];
        assert_eq!(hnf["pre_floor"], "2/3");
        assert_eq!(hnf["floor"], "0");
        let inputs = hnf["premises"].as_array().unwrap();
        assert_eq!(inputs.len(), 2);
        assert_ne!(inputs[0]["row"], inputs[1]["row"]);
        for input in inputs {
            assert!(input["row"].as_u64().unwrap() < 2);
            assert_eq!(input["direction"], "upper");
            assert_eq!(input["coefficient"], "1/3");
        }
    }
    let proof = reply["proposal"].as_str().unwrap();
    assert!(proof.contains(" by round "));
    let checked: Value = serde_json::from_str(&check_source(proof)).unwrap();
    assert_eq!(checked["checked"], true);
    println!("Independently replayed {kind}");
}

fn twice() {
    replay(
        include_str!("../../examples/twice.open.caf"),
        include_str!("../../examples/twice.caf"),
        1,
    );
}

#[cfg(target_os = "emscripten")]
fn limited() {
    // The pairing rule generates more events than the trace can retain.
    let source = include_str!("observation-limit.caf");
    let reply: Value = serde_json::from_str(&caffeine_worker::suggest_source(source)).unwrap();
    assert_eq!(reply["solver_failed"], false);
    assert_eq!(reply["checked"], false);
    assert_eq!(reply["proposal"], Value::Null);
    let page = &reply["cases"][0];
    assert_eq!(page["solver"], "Z3 could not decide");
    assert_eq!(page["solver_result"]["answer"], "unknown");
    assert_eq!(page["snapshots"].as_array().unwrap().len(), 3);
    let events = page["events"].as_array().unwrap();
    assert_eq!(events.last().unwrap(), "truncated (observation_limit)");
    println!("Retained all three snapshots after trace truncation");
}

#[cfg(target_os = "emscripten")]
fn signed_values() {
    // Literal evaluation needs no arithmetic event. Check the actual
    // conditional sent to Z3 and replay the independently proposed rows.
    let first = |text: &str| text.split_once("\n\n").unwrap().0.to_owned() + "\n";
    let source = first(include_str!("../../examples/conventions.open.caf"));
    let expected = first(include_str!("../../examples/conventions.caf"));
    let reply: Value = serde_json::from_str(&caffeine_worker::suggest_source(&source)).unwrap();
    assert_eq!(reply["checked"], false);
    let page = &reply["cases"][0];
    assert_eq!(page["solver_result"]["answer"], "unsat");
    assert_eq!(page["arithmetic_origin"]["kind"], "source");
    let parsed = page["snapshots"][0]["ordered"].as_str().unwrap();
    assert!(parsed.contains("if -17 >= 0 then divEuclid(-17, 5)"));
    let proposal = reply["proposal"].as_str().unwrap();
    assert_eq!(proposal, expected);
    let proof: Value = serde_json::from_str(&check_source(proposal)).unwrap();
    assert_eq!(proof["checked"], true);
    println!("Independently replayed signed division");
}

#[cfg(target_os = "emscripten")]
fn real_bounds() {
    let source = include_str!("../../examples/real.open.caf");
    let proof = include_str!("../../examples/real.caf");
    for (input, answer) in [
        (source.to_owned(), "unsat"),
        (source.replace("x - y >", "x - y >="), "sat"),
    ] {
        let reply: Value = serde_json::from_str(&caffeine_worker::suggest_source(&input)).unwrap();
        assert_eq!(reply["checked"], false);
        let page = &reply["cases"][0];
        assert_eq!(page["solver_result"]["answer"], answer);
        if answer == "unsat" {
            assert_eq!(page["arithmetic_origin"]["kind"], "solver");
            assert_eq!(reply["proposal"], proof);
        } else {
            assert!(reply["proposal"].is_null());
        }
        assert!(
            page["snapshots"][0]["ordered"]
                .as_str()
                .unwrap()
                .contains("1.0")
        );
    }
    let valid: Value = serde_json::from_str(&check_source(proof)).unwrap();
    assert_eq!(valid["checked"], true);
    let weakened = proof.replace("x - y >", "x - y >=");
    let invalid: Value = serde_json::from_str(&check_source(&weakened)).unwrap();
    assert_eq!(invalid["status"], "input-error");
    println!("Independently replayed Real half-weights and rejected the weak premise");
}

fn main() {
    twice();
    #[cfg(target_os = "emscripten")]
    {
        rounded(
            include_str!("../../examples/integer_cut.open.caf"),
            "integer_cut",
        );
        rounded(include_str!("../../examples/parity.open.caf"), "rewrite");
        replay(
            include_str!("../../examples/evalAgree.open.caf"),
            include_str!("../../examples/evalAgree.caf"),
            3,
        );
        replay(
            include_str!("../../examples/signed_divisor.open.caf"),
            include_str!("../../examples/signed_divisor.caf"),
            1,
        );
        replay(
            include_str!("../../examples/sign.open.caf"),
            include_str!("../../examples/sign.caf"),
            3,
        );
        signed_values();
        word_values();
        real_bounds();
        mixed_bounds();
        mixed_split();
        replay(
            include_str!("../../examples/real_square.open.caf"),
            include_str!("../../examples/real_square.caf"),
            1,
        );
        limited();
        twice();
        assert!(caffeine_z3::solve("; caffeine-close\n(invalid").is_err());
        let failed = caffeine_worker::suggest_source(include_str!("../../examples/twice.open.caf"));
        let reply: Value = serde_json::from_str(&failed).unwrap();
        assert_eq!(reply["solver_failed"], true);
        assert_eq!(reply["cases"][0]["notes"][0], "Z3 worker already used");
        assert_eq!(reply["checked"], false);
        assert_eq!(reply["proposal"], Value::Null);
    }
}

#[cfg(target_os = "emscripten")]
fn mixed_bounds() {
    let source = include_str!("../../examples/mixed.open.caf");
    let proof = include_str!("../../examples/mixed.caf");
    for (text, answer) in [
        (source.to_owned(), "unsat"),
        (source.replace(">= -1", ">= 0"), "sat"),
    ] {
        let reply: Value = serde_json::from_str(&caffeine_worker::suggest_source(&text)).unwrap();
        let page = &reply["cases"][0];
        assert_eq!(page["solver_result"]["answer"], answer);
        assert_eq!(reply["checked"], false);
        assert!(
            page["snapshots"][0]["ordered"]
                .as_str()
                .unwrap()
                .contains("toReal(n)")
        );
        if answer == "sat" {
            assert!(reply["proposal"].is_null());
        } else {
            assert_eq!(reply["proposal"], proof);
            assert_eq!(page["arithmetic_origin"]["kind"], "source");
        }
    }
    let valid: Value = serde_json::from_str(&check_source(proof)).unwrap();
    assert_eq!(valid["checked"], true);
    println!("Replayed the mixed strict bound without rounding a continuous quantity");
}

#[cfg(target_os = "emscripten")]
fn mixed_split() {
    let source = include_str!("../../examples/mixed_cut.open.caf");
    let proof = include_str!("../../examples/mixed_cut.caf");
    let reply: Value = serde_json::from_str(&caffeine_worker::suggest_source(source)).unwrap();
    let page = &reply["cases"][0];
    assert_eq!(reply["proposal"], proof);
    assert_eq!(page["arithmetic_origin"]["kind"], "source");
    assert_eq!(page["solver_result"]["answer"], "unsat");
    assert_eq!(reply["checked"], false);
    let events = page["typed_events"].as_array().unwrap();
    let sides: Vec<_> = events
        .iter()
        .filter(|e| e["data"]["kind"] == "linear_conflict")
        .map(|e| e["data"]["rows"][0]["negated"].as_bool().unwrap())
        .collect();
    assert_eq!(sides, [true, false]);
    let valid: Value = serde_json::from_str(&check_source(proof)).unwrap();
    assert_eq!(valid["checked"], true);
    let wrong = proof.replace("right 1 @guard", "right 2 @guard");
    let invalid: Value = serde_json::from_str(&check_source(&wrong)).unwrap();
    assert_eq!(invalid["status"], "input-error");
    println!("Replayed both sides of the mixed split and rejected an altered right arm");
}

#[cfg(target_os = "emscripten")]
fn word_values() {
    let source = include_str!("../../examples/word.open.caf");
    let reply: Value = serde_json::from_str(&caffeine_worker::suggest_source(source)).unwrap();
    assert_eq!(reply["checked"], false);
    let page = &reply["cases"][0];
    assert_eq!(page["solver_result"]["answer"], "unsat");
    assert_eq!(page["arithmetic_origin"]["kind"], "source");
    assert!(
        page["snapshots"][0]["ordered"]
            .as_str()
            .unwrap()
            .contains("wordAdd(")
    );
    let proposal = reply["proposal"].as_str().unwrap();
    assert_eq!(proposal, include_str!("../../examples/word.caf"));
    let proof: Value = serde_json::from_str(&check_source(proposal)).unwrap();
    assert_eq!(proof["checked"], true);
    println!("Replayed a symbolic byte increment and its inverse");
}
