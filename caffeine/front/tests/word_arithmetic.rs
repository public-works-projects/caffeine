//! R-ARITH-FW-01. Exercise independent replay of typed word certificates.
#![forbid(unsafe_code)]

use caffeine_front::{parser::parse, service::check_source};
use serde_json::Value;

fn proof(params: &str, fact: &str, goal: &str, rule: &str) -> String {
    format!(
        "spec checkedWord({params}) {{ {goal} }}
proof checkedWord {{
    arith value: {fact} by {rule}
    close
}}"
    )
}

fn status(source: &str, expected: &str) {
    let reply: Value = serde_json::from_str(&check_source(source)).unwrap();
    assert_eq!(reply["status"], expected, "{source}\n{reply}");
}

fn proves(params: &str, conclusion: &str) {
    status(&proof(params, conclusion, conclusion, "word"), "checked");
}

fn refuses(params: &str, fact: &str, rule: &str) {
    let source = proof(params, fact, "true", rule);
    parse(&source).expect("control must reach independent replay");
    status(&source, "input-error");
}

fn check_polarity(formula: &str) {
    proves("", formula);
    let complement = formula
        .strip_prefix("not ")
        .map_or_else(|| format!("not {formula}"), str::to_owned);
    refuses("", &complement, "word");
}

#[test]
fn wrapping_results_and_disequalities_preserve_the_full_width() {
    for (width, max) in [
        (1, "1"),
        (8, "255"),
        (32, "4294967295"),
        (64, "18446744073709551615"),
    ] {
        let zero = format!("word({width}, 0)");
        let one = format!("word({width}, 1)");
        let max = format!("word({width}, {max})");
        proves("", &format!("wordAdd({max}, {one}) = {zero}"));
        proves("", &format!("{max} = wordSub({zero}, {one})"));
        proves("", &format!("wordSub({zero}, {one}) != {zero}"));
        refuses("", &format!("wordAdd({max}, {one}) = {one}"), "word");
        refuses("", &format!("wordSub({zero}, {one}) != {max}"), "word");
    }
    proves(
        "",
        "wordAdd(wordSub(word(8, 0), word(8, 1)), word(8, 2)) = word(8, 1)",
    );
}

#[test]
fn word_orders_distinguish_the_sign_bit_and_inclusive_endpoint() {
    for (width, high) in [(1, "1"), (8, "128"), (64, "9223372036854775808")] {
        let zero = format!("word({width}, 0)");
        let high = format!("word({width}, {high})");
        for formula in [
            format!("wordUlt({zero}, {high})"),
            format!("wordSlt({high}, {zero})"),
            format!("not wordUlt({high}, {zero})"),
            format!("not wordSlt({zero}, {high})"),
            format!("wordUle({high}, {high})"),
            format!("wordSle({high}, {high})"),
            format!("not wordUle({high}, {zero})"),
            format!("not wordSle({zero}, {high})"),
        ] {
            check_polarity(&formula);
        }
    }
}

#[test]
fn overflow_uses_the_original_operands_and_the_selected_view() {
    for formula in [
        "wordUaddo(word(1, 1), word(1, 1))",
        "wordSaddo(word(1, 1), word(1, 1))",
        "wordUaddo(word(8, 255), word(8, 1))",
        "not wordSaddo(word(8, 255), word(8, 1))",
        "not wordUaddo(word(8, 127), word(8, 1))",
        "wordSaddo(word(8, 127), word(8, 1))",
        "wordUsubo(word(8, 0), word(8, 1))",
        "not wordSsubo(word(8, 0), word(8, 1))",
        "not wordUsubo(word(8, 128), word(8, 1))",
        "wordSsubo(word(8, 128), word(8, 1))",
        "wordSsubo(word(8, 0), word(8, 128))",
        "wordUaddo(word(64, 18446744073709551615), word(64, 1))",
        "wordSsubo(word(64, 9223372036854775808), word(64, 1))",
    ] {
        check_polarity(formula);
    }
}

#[test]
fn cancellation_requires_the_same_exact_typed_addend() {
    let params = "x: Word[32], c: Word[32], d: Word[32]";
    proves(params, "wordSub(wordAdd(x, word(32, 1)), word(32, 1)) = x");
    proves(params, "x = wordSub(wordAdd(x, c), c)");

    for formula in [
        "wordSub(wordAdd(x, c), d) = x",
        "wordSub(wordAdd(x, c), c) != x",
        "wordUlt(x, c)",
        "wordUaddo(x, c)",
    ] {
        refuses(params, formula, "word");
    }
}

#[test]
fn word_rules_cannot_prove_scalar_or_cross_width_claims() {
    let params = "x: Word[8], y: Word[32], n: Int, r: Real, p: Bool";
    for formula in [
        "n = n",
        "r = r",
        "x = y",
        "word(1, 1) != word(8, 1)",
        "wordAdd(x, y) = x",
        "wordSlt(x, n)",
        "wordSaddo(r, r)",
        "wordUsubo(x, p)",
        "wordAdd(x, x)",
        "wordSlt(x, x) = x",
    ] {
        refuses(params, formula, "word");
    }
    refuses("", "wordAdd(word(8, 255), word(8, 1)) = word(8, 0)", "norm");
}
