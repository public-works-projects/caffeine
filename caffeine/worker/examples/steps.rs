//! Exercise the same linked solver API as Studio in a disposable host.
#![forbid(unsafe_code)]
use serde_json::{Value, json};

fn suggest(source: &str) -> Value {
    let reply: Value =
        serde_json::from_str(&caffeine_worker::suggest_steps_source(source)).unwrap();
    assert_eq!(reply["checked"], false, "{reply}");
    assert_eq!(reply["solver_failed"], false, "{reply}");
    assert_eq!(reply["cases"].as_array().unwrap().len(), 1);
    reply
}

fn main() {
    let twice = include_str!("../../examples/steps/twice.open.caf");
    let reply = suggest(twice);
    assert_eq!(
        reply["proposal"],
        include_str!("../../examples/steps/twice.caf"),
        "{reply}"
    );
    assert_eq!(reply["lines"][1]["observed"]["arguments"], json!(["f(a)"]));
    assert_eq!(
        reply["lines"][1]["constructed"]["premises"],
        json!(["P(f(a))"])
    );
    println!("{reply}");
    #[cfg(target_os = "emscripten")]
    additional(twice);
}

#[cfg(target_os = "emscripten")]
fn additional(twice: &str) {
    survey::survey(caffeine_worker::suggest_steps_source);
    let parts = suggest(include_str!("../../examples/steps/parts.open.caf"));
    assert_eq!(
        parts["proposal"],
        include_str!("../../examples/steps/parts.caf"),
        "{parts}"
    );
    equality();
    let both = include_str!("../../examples/steps/both.caf");
    let empty = format!(
        "{}proof trial {{ allow both, supply\n}}",
        both.split_once("proof trial").unwrap().0
    );
    let reply = suggest(&empty);
    assert_eq!(
        reply["cases"][0]["lines"],
        json!([
            "assume P(a)",
            "Q(a) by supply(a)",
            "R(a) by both(a)",
            "close"
        ]),
        "{reply}"
    );
    assert_eq!(
        reply["lines"][2]["constructed"]["premises"],
        json!(["P(a)", "Q(a)"])
    );

    let multi = "sort A sort B predicate P(A,B) predicate Q(B,A)
        postulate spec swap(x:A,y:B) { P(x,y) implies Q(y,x) }
        spec trial(a:A,b:B) { P(a,b) implies Q(b,a) } proof trial { allow swap\nclose }";
    let reply = suggest(multi);
    assert_eq!(
        reply["lines"][1]["text"], "Q(b, a) by swap(a, b)",
        "{reply}"
    );

    let invalid = twice.replace("P(x) implies P(f(x))", "P(f(x)) implies P(x)");
    let reply = suggest(&invalid);
    assert!(reply["proposal"].is_null(), "{reply}");
    println!("Steps writer replayed twice, both, and two-sorted swap. Reverse rule left open.");
}

#[cfg(target_os = "emscripten")]
fn equality() {
    for (source, count) in [
        (include_str!("../../examples/steps/symmetry.open.caf"), 2),
        (include_str!("../../examples/steps/oneToOne.open.caf"), 6),
        (include_str!("../../examples/steps/transport.open.caf"), 4),
    ] {
        let reply = suggest(source);
        assert!(reply["proposal"].is_string(), "{reply}");
        assert_eq!(reply["lines"].as_array().unwrap().len(), count, "{reply}");
    }
    println!("Replayed Steps symmetry, oneToOne and transport.");
}

#[cfg(target_os = "emscripten")]
#[path = "../tests/sorts/survey.rs"]
mod survey;
