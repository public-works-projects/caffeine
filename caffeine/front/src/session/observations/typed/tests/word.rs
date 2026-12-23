//! Word projection controls use the fork's observed native kinds.
use super::{event, json, render, typed_events};
use crate::session::observations::typed::tree::{arithmetic_term, sort, term};
use serde_json::Value;

fn bits(width: u64) -> Value {
    json!({"word": width})
}

fn app(name: &str, kind: u64, sort: Value, args: Vec<Value>) -> Value {
    json!(["app", name, kind, sort, args])
}

fn literal(width: u64, payload: &str) -> Value {
    app(payload, 1024, bits(width), vec![])
}

fn local(name: &str, width: u64) -> Value {
    app(name, 49167, bits(width), vec![])
}

#[test]
fn native_operations_require_the_exact_word_rank() {
    for (name, kind, surface, result) in [
        ("bvadd", 1028, "wordAdd", bits(8)),
        ("bvsub", 1029, "wordSub", bits(8)),
        ("bvult", 1045, "wordUlt", json!("Bool")),
        ("bvslt", 1046, "wordSlt", json!("Bool")),
        ("bvule", 1041, "wordUle", json!("Bool")),
        ("bvsle", 1042, "wordSle", json!("Bool")),
        ("bvuaddo", 49165, "wordUaddo", json!("Bool")),
        ("bvsaddo", 49165, "wordSaddo", json!("Bool")),
        ("bvusubo", 49165, "wordUsubo", json!("Bool")),
        ("bvssubo", 49165, "wordSsubo", json!("Bool")),
    ] {
        let x = local("x", 8);
        let y = literal(8, "255");
        let accepted = app(name, kind, result.clone(), vec![x.clone(), y.clone()]);
        assert_eq!(
            term(&accepted).unwrap(),
            format!(
                "{surface}(x: Word[8], word(8, 255): Word[8]): {}",
                sort(&result).unwrap()
            )
        );
        assert_eq!(
            arithmetic_term(&accepted).unwrap(),
            format!("{surface}(x, word(8, 255))")
        );
        for rejected in [
            app(name, 49167, result.clone(), vec![x.clone(), y.clone()]),
            app(name, kind, json!("Int"), vec![x.clone(), y]),
            app(name, kind, result.clone(), vec![x.clone(), local("y", 32)]),
            app(name, kind, result, vec![x]),
        ] {
            assert!(
                term(&rejected)
                    .unwrap()
                    .starts_with(&format!("\"{name}\"(")),
                "{rejected}"
            );
        }
    }
}

#[test]
fn opaque_aliases_and_native_operators_cannot_share_a_rendered_identity() {
    let x = local("x", 8);
    let args = vec![x.clone(), x];
    let builtin = app("bvadd", 1028, bits(8), args.clone());
    let raw_user = app("bvadd", 49167, bits(8), args.clone());
    let aliased = app("$caffeine.user.bvadd", 49167, bits(8), args.clone());
    let forged = app("$caffeine.user.bvadd", 1028, bits(8), args.clone());
    let similar = app("$caffeine.user.bvadd2", 49167, bits(8), args.clone());
    let source_name = app("wordAdd", 1028, bits(8), args);
    for (node, expected) in [
        (builtin, "wordAdd(x, x)"),
        (aliased, "bvadd(x, x)"),
        (raw_user, "\"bvadd\"(x, x)"),
        (forged, "\"$caffeine.user.bvadd\"(x, x)"),
        (similar, "\"$caffeine.user.bvadd2\"(x, x)"),
        (source_name, "\"wordAdd\"(x, x)"),
    ] {
        assert_eq!(arithmetic_term(&node).as_deref(), Some(expected));
    }
}

#[test]
fn bnum_payloads_and_sort_tags_are_canonical_through_128_bits() {
    for (width, payload, expected) in [
        (1, "1", "word(1, 1): Word[1]"),
        (8, "255", "word(8, 255): Word[8]"),
        (
            64,
            "18446744073709551615",
            "word(64, 18446744073709551615): Word[64]",
        ),
        (
            128,
            "340282366920938463463374607431768211455",
            "(_ bv340282366920938463463374607431768211455 128): Word[128]",
        ),
    ] {
        assert_eq!(term(&literal(width, payload)).as_deref(), Some(expected));
    }
    for node in [
        literal(0, "0"),
        literal(129, "0"),
        literal(1, "2"),
        literal(8, "-1"),
        literal(8, "01"),
        literal(8, "256"),
        literal(128, "340282366920938463463374607431768211456"),
        app("1", 1024, json!("Int"), vec![]),
        app("1", 1024, bits(8), vec![literal(8, "1")]),
        app("1", 1024, json!({"word":8,"datatype":"Byte"}), vec![]),
    ] {
        assert!(term(&node).is_none(), "{node}");
        assert!(arithmetic_term(&node).is_none(), "{node}");
    }
    assert!(sort(&json!({"word":"8"})).is_none());
    assert!(sort(&json!({"word":8,"args":[]})).is_none());
    assert_eq!(
        sort(&json!({"sort":"Box","args":[bits(128)]})).as_deref(),
        Some("Box[Word[128]]")
    );
}

#[test]
fn wide_raw_extraction_keeps_its_indices_and_result_width() {
    let largest = literal(128, "340282366920938463463374607431768211455");
    let capture = json!([
        "app", {"indexed":"extract","indices":[127,127]}, 1059, bits(1), [largest]
    ]);
    assert_eq!(
        term(&capture).as_deref(),
        Some(
            "extract[127, 127]((_ bv340282366920938463463374607431768211455 128): Word[128]): Word[1]"
        )
    );
    for (high, low, width, kind) in [
        (128, 127, 1, 1059),
        (0, 1, 1, 1059),
        (127, 127, 8, 1059),
        (127, 127, 1, 1028),
    ] {
        let mut bad = capture.clone();
        bad[1]["indices"] = json!([high, low]);
        bad[2] = json!(kind);
        bad[3]["word"] = json!(width);
        assert!(term(&bad).is_none(), "{bad}");
    }
    let wide = app(
        "bvadd",
        1028,
        bits(128),
        vec![local("x", 128), local("y", 128)],
    );
    assert_eq!(
        term(&wide).as_deref(),
        Some("bvadd[128](x: Word[128], y: Word[128]): Word[128]")
    );
    let mut alias = wide;
    alias[1] = json!("$caffeine.user.bvadd");
    alias[2] = json!(49167);
    assert_eq!(arithmetic_term(&alias).as_deref(), Some("bvadd(x, y)"));
}

#[test]
fn quantified_word_events_display_ranks_without_rewriting_raw_evidence() {
    let data = json!({
        "quantifier": [["forall", [["$caffeine.user.bvadd", bits(8)]],
            ["app", "bvult", 1045, "Bool", [["var", 0, bits(8)], literal(8,"1")]],
            {"qid": "bound"}]],
        "binder": 0,
        "term": [literal(8, "255")]
    });
    let events = [event("der", data.clone())];
    let (_, display) = render(&events);
    assert_eq!(
        display,
        [
            "Equality elimination · bound(bvadd: Word[8]) · ranks wordUlt(Word[8], Word[8]) → Bool · bvadd: Word[8] ↦ word(8, 255): Word[8]"
        ]
    );
    assert_eq!(typed_events(&events)[0]["data"], data);
}
