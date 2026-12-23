#![forbid(unsafe_code)]

use caffeine_steps::check_source;
use serde_json::{Value, json};

const TWICE: &str = include_str!("../../examples/steps/twice.caf");
const FIRST: &str = "P(f(a)) by step(a)";
const LAST: &str = "P(f(f(a))) by step(f(a))";

fn inspect(source: &str, cursor: usize) -> Value {
    serde_json::from_str(&check_source(source, cursor)).unwrap()
}

fn at(source: &str, text: &str) -> Value {
    inspect(source, source.find(text).unwrap())
}

fn slice<'a>(source: &'a str, span: &Value) -> &'a str {
    let at = |key: &str| span[key].as_u64().unwrap() as usize;
    &source[at("start")..at("end")]
}

#[test]
fn exact_owner_example_and_first_order_origins() {
    let doc = at(TWICE, "close");
    assert_eq!(doc["checker"], "steps");
    assert_eq!(doc["status"], "checked", "{doc}");
    assert_eq!(doc["checked"], true);
    assert_eq!(doc["specs"][0]["postulates"], json!(["step"]));
    assert_eq!(doc["postulate_forms"], json!({"step":"inline"}));
    let scope = &doc["scope"];
    assert_eq!(scope["goal"], "P(f(f(a)))");
    assert_eq!(scope["parameters"][0]["name"], "a");
    assert_eq!(scope["parameters"][0]["sort"], "A");
    assert!(slice(TWICE, &scope["span"]).starts_with("proof twice"));
    let facts = scope["facts"].as_array().unwrap();
    assert_eq!(facts.len(), 3);
    assert_eq!(facts[0]["formula"], "P(a)");
    assert_eq!(facts[0]["reason"], "assume");
    assert_eq!(facts[0]["inputs"], json!([]));
    assert_eq!(facts[1]["formula"], "P(f(a))");
    assert_eq!(facts[2]["reason"], "step(f(a))");
    assert_eq!(slice(TWICE, &facts[2]["span"]), LAST);
    assert_eq!(slice(TWICE, &facts[2]["inputs"][0]), FIRST);
    assert!(slice(TWICE, &facts[2]["inputs"][1]).starts_with("postulate spec step"));
    let long = TWICE
        .replace("postulate spec", "spec")
        .replace("\nspec twice", "postulate step\nspec twice");
    let separate = at(&long, "close");
    assert_eq!(
        separate["specs"][0]["statement"],
        doc["specs"][0]["statement"]
    );
    assert_eq!(
        separate["specs"][0]["postulates"],
        doc["specs"][0]["postulates"]
    );
    assert_eq!(separate["postulate_forms"], json!({"step":"separate"}));
}

#[test]
fn three_edits_stop_at_the_failing_line_without_publishing_it() {
    let wrong = "P(a) by step(a)";
    for (source, line, message, previous, status) in [
        (
            TWICE.replace(FIRST, ""),
            LAST,
            "step(f(a)) needs P(f(a))",
            1,
            "open",
        ),
        (
            TWICE.replace(FIRST, wrong),
            wrong,
            "step(a) concludes P(f(a)), not P(a)",
            1,
            "invalid",
        ),
        (
            TWICE.replace(LAST, ""),
            "close",
            "Still need P(f(f(a))) before close",
            2,
            "open",
        ),
    ] {
        let doc = at(&source, "close");
        assert_eq!(doc["checked"], false);
        assert_eq!(doc["status"], status, "{doc}");
        assert_eq!(doc["error"]["message"], message);
        assert_eq!(slice(&source, &doc["error"]["span"]), line);
        assert_eq!(doc["specs"], json!([]));
        assert_eq!(doc["scope"]["facts"].as_array().unwrap().len(), previous);
        let earlier = at(&source, "assume");
        assert_eq!(earlier["error"], doc["error"]);
        assert_eq!(earlier["scope"]["facts"], json!([]));
    }
}

#[test]
fn exact_before_and_after_offsets_include_unicode_and_crlf() {
    let source = format!("// λ\n{TWICE}")
        .replace("step", "βήμα")
        .replace('\n', "\r\n");
    let at_assume = at(&source, "assume");
    assert_eq!(at_assume["scope"]["goal"], "P(a) implies P(f(f(a)))");
    assert_eq!(at_assume["scope"]["facts"], json!([]));
    let first = "P(f(a)) by βήμα(a)";
    let end = source.find(first).unwrap() + first.len();
    assert_eq!(
        inspect(&source, end - 1)["scope"]["facts"]
            .as_array()
            .unwrap()
            .len(),
        1
    );
    let after = inspect(&source, end);
    let fact = &after["scope"]["facts"][1];
    assert_eq!(slice(&source, &fact["span"]), first);
    assert_eq!(slice(&source, &fact["inputs"][0]), "assume P(a)");
    assert_eq!(after["scope"]["goal"], "P(f(f(a)))");
    let done = inspect(&source, source.find("close").unwrap() + 5);
    assert!(done["scope"]["goal"].is_null());
    let outside = at(&source, "sort");
    assert!(outside["scope"].is_null());
    assert_eq!(outside["checked"], true);
    for bad in [source.find('λ').unwrap() + 1, source.len() + 1] {
        assert_eq!(inspect(&source, bad)["status"], "invalid");
    }
}

#[test]
fn closing_a_prefix_never_publishes_a_malformed_proof() {
    for source in [
        TWICE.replace("close", "close\n    close"),
        TWICE.trim_end().trim_end_matches('}').to_string(),
    ] {
        let at_end = inspect(&source, source.rfind("close").unwrap() + 5);
        assert_eq!(at_end["checked"], false);
        assert_eq!(at_end["specs"], json!([]));
        assert_eq!(at_end["scope"]["goal"], "P(f(f(a)))");
    }
}

#[test]
fn legacy_and_deferred_syntax_never_reach_another_checker() {
    for text in [
        include_str!("../../examples/twice.caf").to_owned(),
        TWICE.replace("P(a) implies", "h: P(a)\n    show"),
        TWICE.replace("P(a) implies", "show P(a) implies"),
        TWICE.replace("P(a) implies", "P(a) implies P(a) implies"),
        TWICE.replace("P(a) implies", "not P(a) implies"),
        TWICE.replace("P(a) implies", "forall y: A. P(y) implies"),
        TWICE.replace(FIRST, "P(f(a)) by a = f(a)"),
        TWICE.replace(FIRST, "use step(a)"),
    ] {
        let doc = inspect(&text, 0);
        assert_eq!(doc["status"], "unsupported", "{doc}");
        assert_eq!(doc["checked"], false);
    }
}
