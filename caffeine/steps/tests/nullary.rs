#![forbid(unsafe_code)]

use caffeine_steps::{check_source, inspection::bare_calls};
use serde_json::{Value, json};

fn report(src: &str) -> Value {
    serde_json::from_str(&check_source(src, src.rfind("close").unwrap_or(src.len()))).unwrap()
}

fn erase_offsets(v: &mut Value) {
    match v {
        Value::Object(fields) => {
            fields.remove("start");
            fields.remove("end");
            fields.values_mut().for_each(erase_offsets);
        }
        Value::Array(items) => items.iter_mut().for_each(erase_offsets),
        _ => {}
    }
}

#[test]
fn empty_tuples_are_one_application_across_the_entire_proof() {
    let mut reference = None;
    for mask in 0..256 {
        let mut src = String::from(
            "predicate A0 predicate C1 postulate spec r2 { A3 implies C4 }
             spec t { A5 implies C } proof t { allow r2
             assume A6
             C by r7
             close }",
        );
        for i in 0..8 {
            src = src.replace(&i.to_string(), if mask & (1 << i) == 0 { "" } else { "()" });
        }
        let mut doc = report(&src);
        assert_eq!(doc["checked"], true, "{src} {doc}");
        erase_offsets(&mut doc);
        assert_eq!(&doc, reference.get_or_insert_with(|| doc.clone()), "{src}");
    }
}

#[test]
fn canonical_terms_keep_local_substitution_and_byte_spans() {
    let src = "sort S function α -> S function f(S) -> S predicate P(S)
        spec seed() { P(f(α)) } postulate seed()
        postulate spec lift(x: S) { P(x) implies P(f(x)) }
        spec t() { P(f(f(α()))) } proof t() {
        P(f(α())) by seed()
        P(f(f(α))) by  lift(f(α())) // by bogus()
        close }";
    let doc = report(src);
    assert_eq!(doc["checked"], true, "{doc}");
    for facts in [&doc["scope"]["facts"], &doc["scope"]["tree"]["facts"]] {
        for (i, reason) in ["seed()", "lift(f(α()))"].iter().enumerate() {
            let span = &facts[i]["reason_span"];
            let pos = |k: &str| span[k].as_u64().unwrap() as usize;
            assert_eq!(&src[pos("start")..pos("end")], *reason);
            assert_eq!(facts[i]["reason"], reason.replace("()", ""));
        }
    }
    assert_eq!(doc["specs"][0]["statement"], "P(f(f(α)))");
    assert_eq!(doc["specs"][0]["postulates"], json!(["lift", "seed"]));
    let text = "A() by seed( ) // keep ()\nA by seed(// by ()\n)";
    assert_eq!(
        bare_calls(text),
        "A by seed // keep ()\nA by seed// by ()\n"
    );
}

#[test]
fn reasons_are_normalized_before_alias_expansion_and_grouped_lines_stay_separate() {
    let src = "predicate A postulate spec seed { A() } spec t { A or not A() }
        proof t { A by seed
        (A or not A) by not (A() and not A)
        close }";
    let doc = report(src);
    assert_eq!(doc["checked"], true, "{doc}");
    assert_eq!(doc["scope"]["facts"][1]["reason"], "A or not A");
    for reason in ["lem(A)", "lnc(A())", "A or not A()", "not (A and not A())"] {
        let variant = src.replace("not (A() and not A)", reason);
        let mut alt = report(&variant);
        let mut base = doc.clone();
        erase_offsets(&mut alt);
        erase_offsets(&mut base);
        assert_eq!(alt, base);
    }
}

#[test]
fn collisions_and_missing_inputs_never_default_to_an_alternative_reading() {
    for src in [
        "predicate P spec P { P }",
        "postulate spec P { false } predicate P()",
        "sort S predicate P(S) spec t(P: S) { P = P }",
        "sort S postulate spec t(x: S) { x = x } function x -> S",
        "sort S postulate spec t(x: S) { x = x } predicate x",
        "postulate spec refl() { false }",
        "predicate refl",
    ] {
        let doc = report(src);
        assert_eq!(doc["status"], "invalid", "{src} {doc}");
        assert!(
            doc["error"]["message"].as_str().unwrap().contains("Rename"),
            "{doc}"
        );
    }
    for src in [
        "sort S predicate P(S) spec t { P }",
        "sort S function f(S) -> S spec t { f = f }",
        "sort S predicate P postulate spec r(x: S) { P } spec t { P } proof t { P by r\nclose }",
    ] {
        let doc = report(src);
        assert_eq!(doc["status"], "invalid", "{doc}");
        assert!(
            doc["error"]["message"]
                .as_str()
                .unwrap()
                .contains("Expected 1 argument"),
            "{doc}"
        );
    }
    for op in ["lem", "lnc", "lnc()", "lem()"] {
        let src =
            format!("predicate A spec t {{ A or not A }} proof t {{ A or not A by {op}\nclose }}");
        assert_eq!(report(&src)["status"], "invalid");
    }
}

#[test]
fn removing_empty_parentheses_preserves_token_boundaries() {
    let text = "A()and α()by seed()";
    assert_eq!(bare_calls(text), "A and α by seed");
    let src = format!(
        "predicate A predicate α postulate spec seed {{ A and α }}
        spec t {{ α }} proof t {{ {text}\nclose }}"
    );
    assert_eq!(report(&src)["checked"], true);
    assert_eq!(report(&bare_calls(&src))["checked"], true);
}

#[test]
fn reflexivity_is_contextual_and_ranked_refl_can_wrap() {
    let src = "sort S function k -> S predicate refl(S)
        postulate spec seed { refl(k) }
        spec t { refl(k()) } proof t {
          k = k() by refl
          refl
            (k) by seed
          close }";
    let doc = report(src);
    assert_eq!(doc["checked"], true, "{doc}");
    assert_eq!(doc["scope"]["facts"][0]["reason_kind"], "reflexivity");
    let bad = report(&src.replace("spec t { refl(k()) }", "spec t { refl }"));
    assert!(
        bad["error"]["message"]
            .as_str()
            .unwrap()
            .contains("Expected 1 argument"),
        "{bad}"
    );
    let constant = "sort S function refl -> S spec t { refl = refl() }
        proof t { refl() = refl by refl\nclose }";
    assert_eq!(report(constant)["checked"], true);
}

#[test]
fn token_limit_counts_the_same_calls_with_or_without_parentheses() {
    let terms = (0..2100)
        .map(|i| format!("predicate p{i}()\n"))
        .collect::<String>();
    let calls = terms + "spec t { p0() or not p0 } proof t { p0 or not p0 by lem(p0())\nclose }";
    assert_eq!(report(&calls)["checked"], true);
    assert_eq!(report(&bare_calls(&calls))["checked"], true);
}

#[test]
fn a_grouped_claim_after_an_offer_is_a_new_line() {
    for setting in ["allow seed", "allow seed()", "allow seed(\n)"] {
        let src = format!(
            "predicate A predicate B postulate spec seed {{ A and B }}
            spec t {{ B }} proof t {{ {setting}
            (A and B) by seed
            close }}"
        );
        let doc = report(&src);
        assert_eq!(doc["checked"], true, "{doc}");
        let facts = &doc["scope"]["tree"]["facts"];
        assert!(facts[0]["reason_span"].is_object());
        for i in [1, 2] {
            assert!(facts[i]["reason_span"].is_null());
        }
    }
}
