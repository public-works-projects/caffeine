//! A refusal points at what is wrong and says what to write.
#![forbid(unsafe_code)]
use caffeine_view::check_source;
use serde_json::Value;

const HEAD: &str = "sort T
predicate P predicate Q predicate R(T)
postulate spec p { P }
postulate spec q { P implies Q }
";

// The words that the message points at, and the message.
fn told(source: &str) -> (String, String) {
    let doc: Value = serde_json::from_str(&check_source(source, 0)).unwrap();
    let error = &doc["error"];
    let at = |end: &str| error["span"][end].as_u64().unwrap() as usize;
    let message = error["message"].as_str().unwrap().to_owned();
    (source[at("start")..at("end")].to_owned(), message)
}

fn proof(body: &str) -> (String, String) {
    told(&format!(
        "{HEAD}spec s(x: T, y: T) {{ P and Q }}\nproof s {{\n{body}\n}}"
    ))
}

#[test]
fn a_line_without_a_reason_is_named_itself() {
    let message = "This line has no reason. Write `by` and what gives it";
    for (body, line) in [
        ("P by p\nP and P\ndone", "P and P"),
        ("P by p\nx = y\nQ by q\ndone", "x = y"),
        ("if P { Q }\ndone", "Q"),
        ("P by p\nP", "P"),
    ] {
        assert_eq!(proof(body), (line.to_owned(), message.to_owned()), "{body}");
    }
    // The reason may stand on the next line.
    assert_eq!(proof("P\nby p\nQ by q\nR(x) by p\ndone").0, "R(x) by p");
    let (at, message) = proof("P Q\ndone");
    assert_eq!((at.as_str(), message.as_str()), ("Q", "Expected `by`"));
}

#[test]
fn other_spellings_are_told_the_right_one() {
    let unequal = ("x != y".to_owned(), "Write `not x = y`".to_owned());
    assert_eq!(proof("x != y by p\ndone"), unequal);
    assert_eq!(proof("P by x != y\ndone"), unequal);
    let spec = format!("{HEAD}spec s(x: T, y: T) {{ x != y }}");
    assert_eq!(told(&spec), unequal);
    let (at, message) = proof("if P { P by p } else if Q { Q by Q }\ndone");
    assert_eq!(at, "if");
    assert_eq!(message, "Write `else { if .. { .. } }`");
}

#[test]
fn a_reserved_word_is_no_name() {
    let message = |word: &str| format!("Expected a name. `{word}` is a reserved word");
    for (source, word) in [
        ("predicate show", "show"),
        ("sort proof", "proof"),
        ("sort T predicate P(T) spec s(use: T) { P(use) }", "use"),
    ] {
        assert_eq!(told(source), (word.to_owned(), message(word)));
    }
    assert_eq!(told("predicate 3").1, "Expected a name");
}

// Only for the change of the word, and can go with that message.
#[test]
fn the_old_last_word_names_the_new_one() {
    let source = format!("{HEAD}spec s {{ P }} proof s {{ P by p\nclose }}");
    let message = "Write `done`. `close` is the old word for it";
    assert_eq!(told(&source), ("close".to_owned(), message.to_owned()));
}
