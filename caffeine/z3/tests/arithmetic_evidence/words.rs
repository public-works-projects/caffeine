use super::solve_fresh;
use serde_json::{Value, json};

const BNUM: u64 = 1024;
const BADD: u64 = 1028;
const BSUB: u64 = 1029;
const CONCAT: u64 = 1056;
const EXTRACT: u64 = 1059;
const INTERNAL: u64 = 49165;
const UNINTERPRETED: u64 = 49167;

fn observe(query: &str, verdict: &str) -> [Value; 3] {
    let result = solve_fresh(&format!("; caffeine-close\n; rlimit 100000\n{query}"));
    assert_eq!(result.output.lines().next(), Some(verdict), "{query}");
    result
        .assertions
        .iter()
        .map(|text| serde_json::from_str(text).expect("native snapshot JSON"))
        .collect::<Vec<_>>()
        .try_into()
        .expect("Parsed, Asserted and Returned snapshots")
}

fn has_app(tree: &Value, matches: &impl Fn(&[Value]) -> bool) -> bool {
    tree.as_array().is_some_and(|items| {
        (items.len() == 5 && items[0] == "app" && matches(items))
            || items.iter().any(|item| has_app(item, matches))
    })
}

fn has_rank(tree: &Value, name: &str, kind: u64, sort: Value) -> bool {
    has_app(tree, &|app| {
        app[1] == name && app[2] == kind && app[3] == sort
    })
}

fn exact_numeral(tree: &Value, number: u128, width: u64) -> bool {
    let number = number.to_string();
    let sort = json!({"word": width});
    has_app(tree, &|app| {
        app[1] == number && app[2] == BNUM && app[3] == sort && app[4] == json!([])
    })
}

fn word_operations(width: u64) -> String {
    let num = |value| format!("(_ bv{value} {width})");
    let zero = num(0);
    let one = num(1);
    let maximum = num((1_u128 << width) - 1);
    let signed_minimum = num(1_u128 << (width - 1));
    let signed_maximum = num((1_u128 << (width - 1)) - 1);
    format!(
        "(assert (not (and
  (= (bvadd {maximum} {one}) {zero})
  (= (bvsub {zero} {one}) {maximum})
  (bvult {zero} {maximum}) (bvule {zero} {maximum})
  (bvugt {maximum} {zero}) (bvuge {maximum} {zero})
  (bvslt {maximum} {zero}) (bvsle {maximum} {zero})
  (bvsgt {zero} {maximum}) (bvsge {zero} {maximum})
  (bvuaddo {maximum} {one}) (not (bvsaddo {maximum} {one}))
  (bvusubo {zero} {one}) (bvssubo {signed_minimum} {one})
  (bvsaddo {signed_maximum} {one}) (bvssubo {zero} {signed_minimum}))))"
    )
}

#[test]
fn parsed_word_ranks_and_payloads_survive_closed_operations() {
    for width in [8, 64] {
        let [parsed, asserted, returned] = observe(&word_operations(width), "unsat");
        let sort = json!({"word": width});
        assert!(
            exact_numeral(&parsed, (1_u128 << width) - 1, width),
            "{parsed}"
        );
        assert!(has_rank(&parsed, "bvadd", BADD, sort.clone()), "{parsed}");
        assert!(has_rank(&parsed, "bvsub", BSUB, sort), "{parsed}");
        for (name, kind) in [
            ("bvule", 1041),
            ("bvsle", 1042),
            ("bvuge", 1043),
            ("bvsge", 1044),
            ("bvult", 1045),
            ("bvslt", 1046),
            ("bvugt", 1047),
            ("bvsgt", 1048),
            ("bvuaddo", INTERNAL),
            ("bvsaddo", INTERNAL),
            ("bvusubo", INTERNAL),
            ("bvssubo", INTERNAL),
        ] {
            assert!(
                has_rank(&parsed, name, kind, json!("Bool")),
                "{name}: {parsed}"
            );
        }
        for reduced in [asserted, returned] {
            assert_eq!(reduced, json!([["app", "false", 257, "Bool", []]]));
        }
    }
}

#[test]
fn carries_preserve_extract_indices_and_wide_solver_intermediates() {
    for width in [8, 64] {
        let maximum = (1_u128 << width) - 1;
        // The two possible values of the free variable both overflow on +2.
        let query = format!(
            "(declare-const x (_ BitVec {width}))
             (assert (bvuge x (_ bv{} {width})))
             (assert (bvuaddo x (_ bv2 {width})))",
            maximum - 1
        );
        let [parsed, asserted, returned] = observe(&query, "sat");
        let source_sort = json!({"word": width});
        let wide = json!({"word": width + 1});
        assert!(
            has_rank(&parsed, "x", UNINTERPRETED, source_sort),
            "{parsed}"
        );
        assert!(
            has_rank(&parsed, "bvuaddo", INTERNAL, json!("Bool")),
            "{parsed}"
        );
        for stage in [asserted, returned] {
            assert!(has_rank(&stage, "concat", CONCAT, wide.clone()), "{stage}");
            assert!(
                has_app(&stage, &|app| {
                    app[1] == json!({"indexed": "extract", "indices": [width, width]})
                        && app[2] == EXTRACT
                        && app[3] == json!({"word": 1})
                        && app[4][0][3] == wide
                }),
                "{stage}"
            );
        }
    }
}

#[test]
fn free_word_comparison_retains_width_without_indexed_operations() {
    let [parsed, asserted, returned] = observe(
        "(declare-const x (_ BitVec 8))\n(assert (bvult x (_ bv255 8)))",
        "sat",
    );
    assert!(has_rank(&parsed, "bvult", 1045, json!("Bool")), "{parsed}");
    assert!(exact_numeral(&parsed, 255, 8), "{parsed}");
    for stage in [parsed, asserted, returned] {
        assert!(
            has_rank(&stage, "x", UNINTERPRETED, json!({"word": 8})),
            "{stage}"
        );
        assert!(!has_app(&stage, &|app| app[2] == EXTRACT), "{stage}");
    }
}

#[test]
fn raw_word_payloads_do_not_narrow_to_machine_integer_width() {
    let value = u128::MAX;
    let [parsed, _, _] = observe(
        &format!("(assert (= ((_ extract 127 127) (_ bv{value} 128)) (_ bv1 1)))"),
        "sat",
    );
    assert!(exact_numeral(&parsed, value, 128), "{parsed}");
    assert!(exact_numeral(&parsed, 1, 1), "{parsed}");
}
