//! Names that look like misspelt forms, and the colours of definitions.
use caffeine_view::{check_source, tokens_json};
use serde_json::Value;

const HEAD: &str = "data Light { Red, Green, Amber(next: Light) }
data N { Z, S(prev: N) }
data Pair { P(light: Light, count: N) }
function f(Light) -> N
function g(Pair) -> N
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
        (
            "def spec f(x: Light) { match x { Rde { } else { f(x) = Z } } }",
            red,
        ),
        (
            "def spec g(p: Pair) { match p { P(Rde, n) { g(p) = n } else { } } }",
            red,
        ),
        (
            "spec s(x: Light) { x = x } proof s { match x { Green { } Rde { } } done }",
            red,
        ),
        (
            "spec s(p: Pair) { p = p } proof s { match light(p), count(p) { Rde, S(k) { } } done }",
            red,
        ),
        (
            "def spec f(x: Light) { match x { Amber(Gren) { f(x) = Z } else { } } }",
            "`Gren` is not a form. Did you mean `Green`?",
        ),
        // `S` is near, and of another type.
        (
            "def spec f(x: Light) { match x { Amber(T) { f(x) = Z } else { } } }",
            "`T` is not a form",
        ),
        // The file ends too early.
        ("def spec f(x: Light) { match x { Rde { ", red),
    ] {
        assert_eq!(hints(src), [wanted], "{src}");
    }
    for src in [
        "def spec f(x: Light) { match x { Amber(y) { f(x) = Z } else { } } }",
        "def spec f(x: Light) { match x { Amber(Rde) { f(x) = f(Rde) } else { } } }",
        "def spec f(x: Light) { match x { Amber(_) { f(x) = Z } else { } } }",
        "def spec f(x: Light) { match x { Red { f(x) = Z } else { } } }",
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
        "spec s(x: Later) { match x { Rde { } else { } } } data Later",
        "match",
        "match {",
        "def spec f(x: Light) { match",
        "} } match x { Rde",
    ] {
        assert!(hints(src).is_empty(), "{src}: {:?}", hints(src));
    }
}

#[test]
fn a_hint_changes_no_answer() {
    let src = format!(
        "{HEAD}def spec f(x: Light) {{ match x {{ Amber(Rde) {{ f(x) = Z }} else {{ }} }} }}"
    );
    let doc: Value = serde_json::from_str(&check_source(&src, src.len())).unwrap();
    assert_eq!(doc["checked"], true);
    assert_eq!(doc["hints"].as_array().unwrap().len(), 1);
}

#[test]
fn definitions_have_their_colours() {
    let src = "function f(a: N, b: N) -> N decreases a
data N { Z, S(prev: N) }
def spec f(a: N, b: N) { match a { Z { f(a, b) = b } S(k) { f(a, b) = f(k, b) } } }
def spec more(b: N) { g(b) = f(b, b) }
function g(N) -> N";
    let doc: Value = serde_json::from_str(&tokens_json(src)).unwrap();
    assert_eq!(doc["resolved"], false, "`N` stands above its declaration");
    let lines: Vec<_> = src.lines().collect();
    let tokens = doc["tokens"].as_array().unwrap().iter();
    let kinds: Vec<_> = tokens
        .map(|token| {
            let at = |key: &str| token[key].as_u64().unwrap() as usize;
            let word = &lines[at("line")][at("start")..][..at("length")];
            (at("line"), word, token["kind"].as_str().unwrap())
        })
        .collect();
    for wanted in [
        (0, "a", "parameter"),
        (0, "decreases", "keyword"),
        (2, "def", "keyword"),
        (2, "f", "function"),
        (2, "match", "keyword"),
        (2, "k", "parameter"),
        (3, "more", "spec"),
    ] {
        let of = |kind: &&(usize, &str, &str)| kind.0 == wanted.0 && kind.1 == wanted.1;
        assert!(
            kinds.iter().filter(of).all(|kind| *kind == wanted),
            "{wanted:?}"
        );
        assert!(kinds.contains(&wanted), "{wanted:?}\n{kinds:?}");
    }
}
