//! Names that look like misspelt forms.
use caffeine_view::check_source;
use serde_json::Value;

const HEAD: &str = "data Light { Red, Green, Amber(next: Light) }
data N { Z, S(prev: N) }
data Pair { P(light: Light, count: N) }
predicate L(Light)
postulate spec all(x: Light) { L(x) }
spec s(x: Light) { L(x) }
spec t(p: Pair) { L(light(p)) }
def f(n: N) -> Light { f(n) = Red }
";

fn hints(src: &str) -> Vec<String> {
    let src = format!("{HEAD}{src}");
    let doc: Value = serde_json::from_str(&check_source(&src, src.len())).unwrap();
    let hints = doc["hints"].as_array().into_iter().flatten();
    let hint = |hint: &Value| {
        let place = |end: &str| hint["span"][end].as_u64().unwrap() as usize;
        let message = hint["message"].as_str().unwrap();
        let name = &src[place("start")..place("end")];
        assert!(message.starts_with(&format!("`{name}`")));
        message.to_owned()
    };
    hints.map(hint).collect()
}

#[test]
fn a_misspelt_form_is_shown() {
    let red = "`Rde` is not a form. Did you mean `Red`?";
    for (src, wanted) in [
        // The type comes from the input, a part, another heading or a result.
        ("proof s { match x { Rde { } } }", red),
        ("proof t { match p { P(Rde, n) { } } }", red),
        ("proof t { match other { Green { } Rde { } } }", red),
        (
            "proof t { match light(p), count(p) { Rde, S(k) { } } }",
            red,
        ),
        ("proof t { match f(count(p)) { Rde { } } }", red),
        (
            "proof s { match x { Amber(Gren) { } } }",
            "`Gren` is not a form. Did you mean `Green`?",
        ),
        // `S` is near, and of another type.
        ("proof s { match x { Amber(T) { } } }", "`T` is not a form"),
        // The file ends too early.
        ("proof s { match x { Rde { ", red),
    ] {
        assert_eq!(hints(src), [wanted], "{src}");
    }
    for src in [
        "proof s { match x { Amber(y) { } } }",
        "proof s { match x { Amber(Rde) { L(Rde) by all(Rde) } } }",
        "proof s { match x { Amber(_) { } } }",
        "proof s { match x { Red { } } }",
        // Here `match` is a name.
        "predicate Q spec match { Q } proof match { if not Q { } if Q { } }",
        "predicate Q predicate match proof s { if match { if Q { } } }",
        // A brace is missing above the type.
        "proof u { data Late { Dusk } spec v(x: Late) { L(Red) } proof v { match x { Dusk { } } }",
        // Its type is still being written.
        "spec u(x: Later) { L(Red) } proof u { match x { Rde { } } } data Later",
        "match",
        "match {",
        "proof s { match",
        "} } match x { Rde",
    ] {
        assert!(hints(src).is_empty(), "{src}: {:?}", hints(src));
    }
}

#[test]
fn a_hint_changes_no_answer() {
    let ends = "{ L(x) by all(x) }";
    let proof =
        format!("proof s {{ match x {{ Red {ends} Amber(Rde) {ends} else {ends} }}\ndone }}");
    let rest = "proof t { L(light(p)) by all(light(p))\ndone }";
    let src = format!("{HEAD}{proof}\n{rest}");
    let doc: Value = serde_json::from_str(&check_source(&src, src.len())).unwrap();
    assert_eq!(doc["checked"], true);
    assert_eq!(doc["hints"].as_array().unwrap().len(), 1);
}
