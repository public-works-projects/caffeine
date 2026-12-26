#![forbid(unsafe_code)]

use caffeine_view::{MAX_SOURCE_BYTES, check_source, tokens_json};
use serde_json::{Value, json};

const TWICE: &str = include_str!("../../../examples/twice.caf");

fn tokens(source: &str) -> Value {
    serde_json::from_str(&tokens_json(source)).unwrap()
}

fn inspect(source: &str, needle: &str) -> Value {
    serde_json::from_str(&check_source(source, source.find(needle).unwrap())).unwrap()
}

fn slice<'a>(source: &'a str, span: &Value) -> &'a str {
    let byte = |k: &str| span[k].as_u64().unwrap() as usize;
    &source[byte("start")..byte("end")]
}

#[test]
fn classify_every_occurrence_in_the_trial_including_both_binders() {
    let reply = tokens(TWICE);
    assert_eq!(reply["resolved"], true);
    assert_eq!(reply["unit"], "scalar");
    let mut names = Vec::new();
    for token in reply["tokens"].as_array().unwrap() {
        let n = |key: &str| token[key].as_u64().unwrap() as usize;
        let line = TWICE.lines().nth(n("line")).unwrap();
        let name = &line[n("start")..n("start") + n("length")];
        let kind = match name {
            "sort" | "function" | "predicate" | "postulate" | "spec" | "implies" | "proof"
            | "allow" | "assume" | "by" | "done" => "keyword",
            "P" | "f" => "function",
            "step" | "twice" => "spec",
            "a" | "x" => "parameter",
            "A" => "sort",
            _ => panic!("unexpected token {name}"),
        };
        assert_eq!(token["kind"], kind, "{name}");
        names.push(name);
    }
    let words: Vec<_> = TWICE
        .split(|c: char| !c.is_alphabetic())
        .filter(|s| !s.is_empty())
        .collect();
    assert_eq!(names, words);
}

#[test]
fn scalar_columns_include_comments_and_all_line_endings() {
    let src = "// 🔥\r\nsort 数据 // é\rpredicate Φ(数据)\n@";
    let reply = tokens(src);
    let tokens = &reply["tokens"];
    assert_eq!(
        tokens[0],
        json!({"kind":"comment","line":0,"start":0,"length":4})
    );
    assert_eq!(
        tokens[2],
        json!({"kind":"sort","line":1,"start":5,"length":2})
    );
    assert_eq!(
        tokens[3],
        json!({"kind":"comment","line":1,"start":8,"length":4})
    );
    assert_eq!(
        tokens[5],
        json!({"kind":"function","line":2,"start":10,"length":1})
    );
    assert_eq!(
        tokens[6],
        json!({"kind":"sort","line":2,"start":12,"length":2})
    );
    assert_eq!(
        tokens[7],
        json!({"kind":"invalid","line":3,"start":0,"length":1})
    );
    assert_eq!(reply["resolved"], false);
}

#[test]
fn highlighting_respects_scope_and_survives_broken_proofs() {
    let source = "sort A
predicate P(A)
spec first(x: A) { P(x) implies P(x) }
spec second(y: A) { P(y) implies P(y) }
proof first {
    assume P(x)
    done
}
proof second {
    assume P(y)
    P(x) by first(y)";
    let reply = tokens(source);
    assert_eq!(reply["resolved"], false);
    let params = reply["tokens"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|token| token["kind"] == "parameter")
        .map(|t| t["line"].as_u64().unwrap())
        .collect::<Vec<_>>();
    assert_eq!(params, [2, 2, 2, 3, 3, 3, 5, 9, 10]);
    let edited = source.replace("P(x) by first(y)", "P(y) by first(y)");
    assert_eq!(tokens(&edited)["resolved"], true);
    assert_eq!(inspect(&edited, "assume P(y)")["checked"], false);
    let limited = tokens(&" ".repeat(MAX_SOURCE_BYTES + 1));
    assert_eq!(limited["tokens"], json!([]));
    assert_eq!(limited["resolved"], false);
}

#[test]
fn statement_goal_and_binder_ranges_track_the_authored_utf8() {
    let src = format!("// β\n{TWICE}")
        .replace("a: A", "α: A")
        .replace("(a)", "(α)")
        .replace("P(α) implies", "P(α) // premise\n    implies")
        .replace('\n', "\r\n");
    let incoming = inspect(&src, "assume");
    let result = inspect(&src, "done");
    assert_eq!(result["checked"], true, "{result}");
    let before = &incoming["scope"];
    let after = &result["scope"];
    let spec = &result["specs"][0];
    assert_eq!(slice(&src, &after["parameters"][0]["span"]), "α");
    assert_eq!(spec["parameters"], after["parameters"]);
    assert_eq!(spec["spec_span"], after["spec_span"]);
    assert!(slice(&src, &spec["spec_span"]).starts_with("spec twice(α: A)"));
    assert_eq!(spec["statement_span"], after["statement_span"]);
    assert_eq!(before["goal_span"], after["statement_span"]);
    assert_eq!(
        slice(&src, &before["goal_span"]),
        "P(α) // premise\r\n    implies P(f(f(α)))"
    );
    assert_eq!(slice(&src, &after["goal_span"]), "P(f(f(α)))");
    let facts = &after["facts"];
    assert_eq!(facts[0]["reason_kind"], "assume");
    assert_eq!(facts[2]["reason_kind"], "application");
    for input in facts[2]["inputs"].as_array().unwrap() {
        let text = slice(&src, input);
        match input["kind"].as_str().unwrap() {
            "rule" => assert!(text.starts_with("postulate spec step")),
            "premise" => assert_eq!(text, "P(f(α)) by step(α)"),
            other => panic!("unexpected input {other}"),
        }
    }
    let done = inspect(&src, "\r\n}\r\n");
    assert_eq!(done["scope"]["goal_span"], Value::Null);
}

#[test]
fn missing_and_mismatched_assumptions_differ_and_replay_stops() {
    let missing = TWICE.replace("assume P(a)", "");
    assert_eq!(inspect(&missing, "done")["status"], "open");
    let wrong = TWICE.replace("assume P(a)", "assume P(f(a))");
    let src = format!(
        "{wrong}\nspec later(x: A) {{ P(x) implies P(x) }}\nproof later {{\nassume P(x)\ndone\n}}"
    );
    let earlier = inspect(&src, "assume P(f(a))");
    let later = inspect(&src, "proof later");
    assert_eq!(earlier["status"], "invalid");
    assert_eq!(earlier["scope"]["facts"], json!([]));
    assert_eq!(earlier["error"], later["error"]);
    // The proof below has its own answer.
    assert_eq!(later["scope"]["spec"], "later");
    assert_eq!(later["specs"].as_array().unwrap().len(), 1);
    assert_eq!(later["specs"][0]["name"], "later");
}

fn kinds(source: &str) -> (Value, Vec<(String, String)>) {
    let reply = tokens(source);
    let all = reply["tokens"].as_array().unwrap().iter().map(|token| {
        let n = |key: &str| token[key].as_u64().unwrap() as usize;
        let line = source.lines().nth(n("line")).unwrap();
        let text = line.chars().skip(n("start")).take(n("length")).collect();
        (text, token["kind"].as_str().unwrap().to_owned())
    });
    let all = all.collect();
    (reply["resolved"].clone(), all)
}

#[test]
fn whole_numbers_are_coloured() {
    let source = "function low(a: Int, b: Int) -> Int decreases a - b
def spec ends(a: Int, b: Int) { a >= 0 and a < b implies low(a, b) = -2^3*a }
proof more {
    decreases -a
    let m = a + 10
    m <= 3 by numbers
    m <= 3 by multiplying m <= 3 by 2
    m <= 3 by dividing m <= 3 by 2
    m <= 3 by squaring m
}
spec more(a: Int) { a <= 3 }";
    let (resolved, all) = kinds(&source.replace("spec more(a: Int) { a <= 3 }", ""));
    assert_eq!(resolved, false, "`a` is no input of an unknown statement");
    assert!(all.iter().all(|(_, kind)| kind != "invalid"), "{all:?}");
    let (head, tail) = source.split_at(source.find("proof").unwrap());
    let (proof, spec) = tail.split_at(tail.find("spec more").unwrap());
    let (resolved, all) = kinds(&format!("{head}{spec}\n{proof}"));
    assert_eq!(resolved, true);
    for (text, kind) in all {
        let wanted = match text.as_str() {
            "Int" => "sort",
            "low" => "function",
            "ends" | "more" => "spec",
            "a" | "b" | "m" => "parameter",
            "0" | "2" | "3" | "10" => "number",
            _ => "keyword",
        };
        assert_eq!(kind, wanted, "{text}");
    }
    // Where `Int` is a sort of the file, a sign is a mistake.
    let (_, all) = kinds("sort Int spec s(a: Int) { a + a = a }");
    assert!(all.contains(&("+".to_owned(), "invalid".to_owned())));
}
