use super::*;

fn application(head: &str, kind: u64, sort: Value, arguments: Vec<Value>) -> Value {
    json!(["app", head, kind, sort, arguments])
}

fn numeral(width: u64, payload: &str) -> Value {
    application(payload, 1024, json!({"word": width}), vec![])
}

fn word_call(head: &str, kind: u64, width: u64, arguments: Vec<Value>) -> Value {
    application(head, kind, json!({"word": width}), arguments)
}

fn typed(fact: Value) -> String {
    json!([fact, {"schemes":[["id", [{"var":"A"}], {"var":"A"}]]}]).to_string()
}

#[test]
fn exact_literals_and_wrapping_round_trip_at_the_smallest_and_largest_widths() {
    for (width, payload) in [(1, "1"), (8, "255"), (64, "18446744073709551615")] {
        let add = word_call(
            "bvadd",
            1028,
            width,
            vec![numeral(width, payload), numeral(width, "1")],
        );
        let fact = logic("=", vec![add, numeral(width, "0")]);
        let raw = json!([fact.clone()]);
        let text = run(raw.clone());
        assert!(text.contains(&format!(
            "wordAdd(word({width}, {payload}), word({width}, 1))"
        )));
        let assertion = format!(
            "(assert (= (bvadd (_ bv{payload} {width}) (_ bv1 {width})) (_ bv0 {width})))",
        );
        assert!(reopen(&text).unwrap().contains(&assertion));
        assert!(
            replay_parametric(&raw.to_string())
                .unwrap()
                .contains(&assertion)
        );
        assert!(
            display_parametric(&typed(fact))
                .unwrap()
                .unwrap()
                .contains("wordAdd(")
        );
    }
}

#[test]
fn preserves_free_variable_ranks_nested_subtraction_and_native_predicate_names() {
    let variable = word_call("n", 49167, 8, vec![]);
    let one = numeral(8, "1");
    let increment = word_call("bvadd", 1028, 8, vec![variable.clone(), one.clone()]);
    let decrement = word_call("bvsub", 1029, 8, vec![increment, one]);
    let mut facts = vec![logic("=", vec![decrement, variable.clone()])];
    let predicates = [
        ("bvult", "wordUlt", 1045),
        ("bvslt", "wordSlt", 1046),
        ("bvule", "wordUle", 1041),
        ("bvsle", "wordSle", 1042),
        ("bvuaddo", "wordUaddo", 49165),
        ("bvsaddo", "wordSaddo", 49165),
        ("bvusubo", "wordUsubo", 49165),
        ("bvssubo", "wordSsubo", 49165),
    ];
    for (native, _, kind) in predicates {
        facts.push(application(
            native,
            kind,
            json!("Bool"),
            vec![variable.clone(), numeral(8, "128")],
        ));
    }
    let raw = json!(facts);
    let text = run(raw.clone());
    let smt = reopen(&text).unwrap();
    assert!(text.contains("constant n: Word[8]"));
    assert!(smt.contains("(declare-fun n () (_ BitVec 8))"));
    assert!(smt.contains("(assert (= (bvsub (bvadd n (_ bv1 8)) (_ bv1 8)) n))"));
    for (native, source, _) in predicates {
        assert!(text.contains(&format!("{source}(n, word(8, 128))")));
        assert!(smt.contains(&format!("(assert ({native} n (_ bv128 8)))")));
    }
    assert_eq!(smt, replay_parametric(&raw.to_string()).unwrap());
}

#[test]
fn native_spellings_and_uninterpreted_aliases_are_distinct_at_the_same_rank() {
    let arguments = vec![numeral(8, "1"), numeral(8, "2")];
    let alias = word_call("$caffeine.user.bvadd", 49167, 8, arguments.clone());
    let interpreted = word_call("bvadd", 1028, 8, arguments);
    let fact = logic("=", vec![alias, interpreted]);
    let text = run(json!([fact.clone()]));
    assert!(text.contains("bvadd(word(8, 1), word(8, 2)) = wordAdd(word(8, 1), word(8, 2))"));
    let declaration =
        "(declare-fun |$caffeine.user.bvadd| ((_ BitVec 8) (_ BitVec 8)) (_ BitVec 8))";
    for smt in [
        reopen(&text).unwrap(),
        replay_parametric(&typed(fact)).unwrap(),
    ] {
        assert!(smt.contains(declaration), "{smt}");
        assert!(smt.contains(
            "(assert (= (|$caffeine.user.bvadd| (_ bv1 8) (_ bv2 8)) (bvadd (_ bv1 8) (_ bv2 8))))"
        ));
    }
}

#[test]
fn word_aliases_coexist_with_named_real_division_and_mixed_builtins() {
    let a = numeral(8, "1");
    let b = numeral(8, "2");
    let alias = application(
        "$caffeine.user.bvsaddo",
        49167,
        json!("Bool"),
        vec![a.clone(), b.clone()],
    );
    let native = application("bvsaddo", 49165, json!("Bool"), vec![a, b]);
    let n = node("n", "Int", vec![]);
    let x = node("x", "Real", vec![]);
    let cast = application("to_real", 526, json!("Real"), vec![n]);
    let quotient = application("/", 522, json!("Real"), vec![cast, x.clone()]);
    let repeating = application("1/3", 512, json!("Real"), vec![]);
    let mixed = application(
        "is_int",
        528,
        json!("Bool"),
        vec![application(
            "+",
            518,
            json!("Real"),
            vec![quotient, repeating],
        )],
    );
    let fact = logic("and", vec![logic("=", vec![alias, native]), mixed]);
    let raw = json!([fact.clone()]);
    let text = run(raw.clone());
    assert!(text.contains("bvsaddo(word(8, 1), word(8, 2)) = wordSaddo(word(8, 1), word(8, 2))"));
    assert!(text.contains("isInt(divReal(toReal(n), x) + divReal(1.0, 3.0))"));
    assert!(reopens_as_division(&text));
    let smt = reopen(&text).unwrap();
    assert!(
        smt.contains(
            "(|$caffeine.user.bvsaddo| (_ bv1 8) (_ bv2 8)) (bvsaddo (_ bv1 8) (_ bv2 8))"
        )
    );
    assert!(smt.contains("(is_int (+ (/ (to_real n) x) (/ 1.0 3.0)))"));
    assert_eq!(smt, replay_parametric(&raw.to_string()).unwrap());
    let view = display_parametric(&typed(fact)).unwrap().unwrap();
    assert!(view.contains("wordSaddo") && view.contains("divReal") && view.contains("isInt"));
}

#[test]
fn preserves_word_sorts_in_datatypes_quantifiers_and_schematic_instantiation() {
    let width = json!({"word": 8});
    let data = json!({"datatype": "Box"});
    let literal = numeral(8, "128");
    let constructor = application("wrap", 2048, data, vec![literal.clone()]);
    let selector = application("bits", 2051, width.clone(), vec![constructor]);
    let fact = logic("=", vec![selector, literal.clone()]);
    let raw = json!([fact, {"datatypes": [["Box", [["wrap", [["bits", width.clone()]]]]]]}]);
    let text = run(raw);
    assert!(text.contains("data Box = wrap(bits: Word[8])"));
    assert!(reopen(&text).unwrap().contains("(bits (_ BitVec 8))"));
    let body = logic("=", vec![json!(["var", 0, width.clone()]), literal.clone()]);
    let raw = json!([["forall", [["x", width]], body,
        {"qid": null, "skid": null, "weight": 1, "patterns": [], "no_patterns": []}]]);
    let text = run(raw);
    assert!(text.contains("forall x: Word[8]. x = word(8, 128)"));
    assert!(
        reopen(&text)
            .unwrap()
            .contains("(forall ((x (_ BitVec 8))) (= x (_ bv128 8)))")
    );
    let call = word_call("id", 49167, 8, vec![literal.clone()]);
    let raw = typed(logic("=", vec![call, literal]));
    assert!(
        replay_parametric(&raw)
            .unwrap()
            .contains("((as id (_ BitVec 8)) (_ bv128 8))")
    );
}

#[test]
fn malformed_word_captures_fail_closed_in_every_view() {
    let arguments = vec![numeral(8, "1"), numeral(8, "2")];
    for invalid in [
        numeral(0, "0"),
        numeral(129, "0"),
        numeral(8, "256"),
        numeral(8, "01"),
        numeral(8, "-1"),
        numeral(64, "18446744073709551616"),
        application("1", 1024, json!({"word": 8, "extra": true}), vec![]),
        application("1", 1024, json!({"word": "8"}), vec![]),
        word_call("bvadd", 49167, 8, arguments.clone()),
        word_call("bvadd", 1029, 8, arguments.clone()),
        word_call("misspelled", 1028, 8, arguments.clone()),
        word_call("bvslt", 1046, 8, arguments.clone()),
        word_call("bvadd", 1028, 16, arguments.clone()),
        word_call("bvadd", 1028, 8, vec![numeral(8, "1"), numeral(16, "2")]),
        word_call("bvadd", 1028, 8, vec![numeral(8, "1")]),
        word_call("bvmul", 1030, 16, arguments),
        json!(["app", {"indexed": "extract", "indices": [6, 3]}, 1059,
               {"word": 3}, [numeral(8, "128")]]),
    ] {
        let fact = logic("=", vec![invalid.clone(), invalid]);
        let raw = json!([fact.clone()]).to_string();
        assert!(render(&raw).is_err(), "{raw}");
        let raw = typed(fact);
        assert!(display_parametric(&raw).is_err(), "{raw}");
        assert!(replay_parametric(&raw).is_err(), "{raw}");
    }
}

#[test]
fn indexed_and_wider_preprocessing_terms_have_exact_raw_smt_replay_only() {
    let max = "340282366920938463463374607431768211455";
    let wide = numeral(128, max);
    let extract = json!(["app", {"indexed": "extract", "indices": [127, 127]}, 1059,
                         {"word": 1}, [wide]]);
    let concat = word_call("concat", 1056, 65, vec![extract, numeral(64, "1")]);
    let multiply = word_call("bvmul", 1030, 65, vec![concat, numeral(65, "3")]);
    let fact = application(
        "bvuge",
        1043,
        json!("Bool"),
        vec![multiply, numeral(65, "2")],
    );
    let raw = json!([fact.clone()]).to_string();
    assert!(render(&raw).unwrap_err().contains("1..=64"));
    assert!(display_parametric(&typed(fact)).is_err());
    let expected = format!(
        "(assert (bvuge (bvmul (concat ((_ extract 127 127) (_ bv{max} 128)) (_ bv1 64)) (_ bv3 65)) (_ bv2 65)))\n"
    );
    assert_eq!(replay_parametric(&raw).unwrap(), expected);
    let extract = json!(["app", {"indexed": "extract", "indices": [7, 7]}, 1059,
                         {"word": 1}, [numeral(8, "128")]]);
    let raw = json!([logic("=", vec![extract, numeral(1, "1")])]).to_string();
    assert!(
        render(&raw)
            .unwrap_err()
            .contains("unsupported indexed snapshot operator 'extract'")
    );
    assert_eq!(
        replay_parametric(&raw).unwrap(),
        "(assert (= ((_ extract 7 7) (_ bv128 8)) (_ bv1 1)))\n"
    );
}

#[test]
fn source_reopen_rejects_invalid_widths_payloads_ranks_and_reserved_names() {
    for fact in [
        "word(01, 0) = word(1, 0)",
        "word(65, 0) = word(1, 0)",
        "word(8, 256) = word(8, 0)",
        "word(64, +1) = word(64, 0)",
        "wordAdd(word(8, 0), word(16, 0)) = word(8, 0)",
        "wordSlt(word(8, 0), 1)",
    ] {
        assert!(reopen(&format!("spec {{\n    {fact}\n    show false\n}}\n")).is_err());
    }
    for declaration in [
        "constant x: Word[0]",
        "constant x: Word[065]",
        "constant wordAdd: Word[8]",
        "sort Word",
    ] {
        assert!(reopen(&format!("{declaration}\nspec {{\n    show false\n}}\n")).is_err());
    }
}
