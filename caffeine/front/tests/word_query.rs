//! R-ARITH-FW-01. Source checks and offline SMT export preserve typed words.
#![forbid(unsafe_code)]

use caffeine_front::{parser::parse, session::run_with_solver};
use serde_json::Value;

fn inspect(source: &str) -> Result<Value, String> {
    let reply = run_with_solver(source, false, |_| {
        panic!("offline word inspection reached the worker")
    })?;
    Ok(reply["cases"][0].clone())
}

const RANKS: &str = "spec ranks(z: Word[1], a: Word[8], b: Word[8], x: Word[32], y: Word[64]) {
    single: z = word(1, 1)
    pattern: y = word(64, 18446744073709551615)
    addition: a = wordAdd(b, word(8, 255))
    ult: wordUlt(a, b)
    slt: wordSlt(a, b)
    ule: wordUle(a, b)
    sle: wordSle(a, b)
    uaddo: wordUaddo(a, b)
    saddo: wordSaddo(a, b)
    usubo: wordUsubo(a, b)
    ssubo: wordSsubo(a, b)
    show x = wordSub(x, word(32, 1))
}
proof ranks { close }
";

#[test]
fn words_export_as_indexed_sorts_literals_and_distinct_smt_operators() {
    let page = inspect(RANKS).unwrap();
    let smt = page["smt"].as_str().unwrap();
    for expected in [
        "(declare-const z (_ BitVec 1))",
        "(declare-const a (_ BitVec 8))",
        "(declare-const x (_ BitVec 32))",
        "(declare-const y (_ BitVec 64))",
        "(assert (= z (_ bv1 1)))",
        "(assert (= y (_ bv18446744073709551615 64)))",
        "(assert (= a (bvadd b (_ bv255 8))))",
        "(assert (not (= x (bvsub x (_ bv1 32)))))",
        "(assert (bvult a b))",
        "(assert (bvslt a b))",
        "(assert (bvule a b))",
        "(assert (bvsle a b))",
        "(assert (bvuaddo a b))",
        "(assert (bvsaddo a b))",
        "(assert (bvusubo a b))",
        "(assert (bvssubo a b))",
    ] {
        assert!(
            smt.lines().any(|line| line == expected),
            "{expected}\n{smt}"
        );
    }
    assert!(!smt.contains("declare-sort"), "{smt}");
    assert!(!smt.contains("$word"), "{smt}");
    let display = page["query"].as_str().unwrap();
    for source in [
        "Word[1]",
        "Word[32]",
        "word(64, 18446744073709551615)",
        "wordAdd(b, word(8, 255))",
        "wordSub(x, word(32, 1))",
        "wordSlt(a, b)",
        "wordUaddo(a, b)",
    ] {
        assert!(display.contains(source), "{source}\n{display}");
    }
}

#[test]
fn authored_smt_operator_names_preserve_user_ranks() {
    let source = "function bvadd(Word[8], Word[8]) -> Word[8]
predicate bvslt(Word[8], Word[8])
spec aliases(bvsub: Word[8], y: Word[8]) {
    bvslt(bvadd(bvsub, y), y)
    wordSlt(wordAdd(bvsub, y), y)
    show bvadd(bvsub, y) = wordAdd(bvsub, y)
}
proof aliases { close }
";
    let page = inspect(source).unwrap();
    let smt = page["smt"].as_str().unwrap();
    for expected in [
        "(declare-const $caffeine.user.bvsub (_ BitVec 8))",
        "(assert ($caffeine.user.bvslt ($caffeine.user.bvadd $caffeine.user.bvsub y) y))",
        "(assert (bvslt (bvadd $caffeine.user.bvsub y) y))",
        "(assert (not (= ($caffeine.user.bvadd $caffeine.user.bvsub y) (bvadd $caffeine.user.bvsub y))))",
    ] {
        assert!(
            smt.lines().any(|line| line == expected),
            "{expected}\n{smt}"
        );
    }
    let display = page["query"].as_str().unwrap();
    assert!(
        display.contains("bvadd(bvsub, y) = wordAdd(bvsub, y)"),
        "{display}"
    );
    assert!(!display.contains("$caffeine.user"), "{display}");
}

#[test]
fn word_indices_are_numeric_and_ordinary_type_arguments_are_sorts() {
    let valid = "function mark[A](A) -> A
spec typed(x: Word[8]) { mark[Word[8]](x) = word(8, 1) }
proof typed { close }
";
    let page = inspect(valid).unwrap();
    assert!(
        page["smt"].as_str().unwrap().contains("(_ BitVec 8)"),
        "{page}"
    );
    assert!(
        page["query"].as_str().unwrap().contains("mark[Word[8]](x)"),
        "{page}"
    );
    for malformed in ["mark[8](x)", "mark[Word[08]](x)", "mark[Word[Int]](x)"] {
        let source = valid.replace("mark[Word[8]](x)", malformed);
        assert!(parse(&source).is_err(), "{source}");
    }
    let wrong_width = valid.replace("mark[Word[8]](x)", "mark[Word[32]](x)");
    parse(&wrong_width).expect("the kernel checks instantiated ranks");
    assert!(inspect(&wrong_width).is_err(), "{wrong_width}");
}

#[test]
fn source_refuses_malformed_word_widths_payloads_and_calls() {
    for sort in [
        "Word",
        "Word[0]",
        "Word[65]",
        "Word[08]",
        "Word[80000000000000000000]",
        "Word[A]",
        "Word[8, 1]",
    ] {
        let source = format!("spec t(x: {sort}) {{ true }}\ntodo t");
        assert!(parse(&source).is_err(), "{source}");
    }
    for expression in [
        "word(0, 0)",
        "word(65, 0)",
        "word(08, 1)",
        "word(8, 01)",
        "word(8, -1)",
        "word(8, 1.0)",
        "word(1, 2)",
        "word(8, 256)",
        "word(64, 18446744073709551616)",
        "wordAdd(x)",
        "wordAdd(x, x, x)",
        "wordAdd[Word[8]](x, x)",
        "word[8](1)",
    ] {
        let source = format!("spec t(x: Word[8]) {{ {expression} = x }}\ntodo t");
        assert!(parse(&source).is_err(), "{source}");
    }
}

#[test]
fn source_declarations_and_binders_cannot_replace_word_ranks() {
    for source in [
        "sort Word",
        "constant word: Word[8]",
        "function wordAdd(Int, Int) -> Int",
        "predicate wordSaddo(Word[8], Word[8])",
        "data Byte = wordSub",
        "spec t(word: Word[8]) { true }\ntodo t",
        "spec t() { forall wordUlt: Word[8]. true }\ntodo t",
    ] {
        assert!(parse(source).is_err(), "{source}");
    }
}

#[test]
fn word_literals_and_operations_are_typed_in_trigger_arguments() {
    let source = "predicate P(Word[8])
spec offer(x: Word[8]) {
    P(wordAdd(x, word(8, 1)))
    trigger P(wordAdd(x, word(8, 1)))
}
postulate offer
spec target(y: Word[8]) { P(y) }
proof target {
    allow offer
    close
}";
    let page = inspect(source).unwrap();
    let term = "(P (bvadd x (_ bv1 8)))";
    assert!(
        page["smt"]
            .as_str()
            .unwrap()
            .contains(&format!(":pattern ({term})")),
        "{page}"
    );
    let bad = source.replace("trigger P(wordAdd(x, word(8", "trigger P(wordAdd(x, word(9");
    let page = inspect(&bad).unwrap();
    assert_eq!(page["smt"], "");
    assert!(
        page["warnings"][0].as_str().unwrap().contains("same width"),
        "{page}"
    );
}
