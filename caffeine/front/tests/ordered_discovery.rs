//! R-TERM-04 TERM-SPLIT. Ordered guards and local search contexts.
use caffeine_discovery::Observation;
use caffeine_front::service::{check_source, suggest_source};
use serde_json::{Value, json};

fn suggest(source: &str, solve: impl FnMut(String) -> Result<Observation, String>) -> Value {
    serde_json::from_str(&suggest_source(source, solve)).unwrap()
}

fn observed(rule: &str, argument: &str) -> Observation {
    Observation {
        output: "unsat\n".into(),
        assertions: vec!["[]".into(); 3],
        events: vec![format!("requested ({rule} {argument})")],
        ..Observation::default()
    }
}

const PREFIX: &str = "sort A
constant a: A
predicate P(A)
predicate Q(A)
predicate S(A)
predicate R(A)
spec seed(x: A) { S(x) }
postulate seed
spec first(x: A) { (S(x) and P(x)) implies R(x) }
postulate first
spec second(x: A) { (S(x) and not P(x) and Q(x)) implies R(x) }
postulate second
spec fallback(x: A) { (S(x) and not P(x) and not Q(x)) implies R(x) }
postulate fallback
spec demo { R(a) }
proof demo {
    allow seed
    close S(a)
    .
    allow fallback
    cases {
        P(a) {
            .
            allow first
            close R(a)
            close
        }
        Q(a) {
            .
            allow second
            close R(a)
        }
        _ { close R(a) }
    }
    close
}";

#[test]
fn a_repaired_prefix_exposes_every_arm_in_order_with_its_own_guards_and_offers() {
    let rules = ["seed", "first", "second", "fallback"];
    let guards: [&[&str]; 4] = [
        &[],
        &["(assert (P a))"],
        &["(assert (not (P a)))", "(assert (Q a))"],
        &["(assert (not (P a)))", "(assert (not (Q a)))"],
    ];
    let mut calls = 0;
    let reply = suggest(PREFIX, |query| {
        let actual = query
            .lines()
            .filter(|line| {
                line.starts_with("(assert (P a")
                    || line.starts_with("(assert (not (P a")
                    || line.starts_with("(assert (Q a")
                    || line.starts_with("(assert (not (Q a")
            })
            .collect::<Vec<_>>();
        assert_eq!(actual, guards[calls], "{query}");
        assert_eq!(query.contains("(assert (S a))"), calls > 0, "{query}");
        for (index, rule) in rules.iter().enumerate() {
            assert_eq!(
                query.contains(&format!(":qid {rule}")),
                index == calls,
                "{query}"
            );
        }
        let obs = observed(rules[calls], "a");
        calls += 1;
        Ok(obs)
    });
    assert_eq!(calls, rules.len(), "{reply}");
    assert_eq!(reply["checked"], false);
    let pages = reply["cases"].as_array().unwrap();
    assert_eq!(pages.len(), 4, "{reply}");
    for (index, (page, name)) in pages
        .iter()
        .zip(["Direct", "case 1", "case 2", "_"])
        .enumerate()
    {
        assert_eq!(page["name"], name);
        assert_eq!(page["check_index"], 0);
        assert_eq!(page["checked"], false);
        assert_eq!(page["preview_effects"].as_array().unwrap().len(), 2);
        if index > 0 {
            assert_eq!(page["dependencies"], json!(["demo"]));
            let origins = page["origins"].as_array().unwrap();
            assert!(origins.contains(&json!("Shared checked statement 1")));
            assert!(origins.contains(&json!(format!("Branch guard 1 · {name}"))));
            assert_eq!(
                origins.contains(&json!(format!("Branch guard 2 · {name}"))),
                index > 1
            );
        }
    }
    let proposal = reply["proposal"]
        .as_str()
        .unwrap_or_else(|| panic!("{reply}"));
    let replay: Value = serde_json::from_str(&check_source(proposal)).unwrap();
    assert_eq!(replay["checked"], true, "{proposal}\n{replay}");
}

#[test]
fn a_sibling_witness_cannot_repair_the_default_or_publish_partial_edits() {
    let source = "sort A
predicate P(A)
predicate Q(A)
predicate R(A)
predicate Done()
spec choose { exists z: A. P(z) }
postulate choose
spec finish(x: A) { P(x) implies Done }
postulate finish
spec demo { Done }
proof demo {
    use choose with shared
    allow finish
    cases {
        Q(shared) {
            use choose with local
            close
        }
        R(shared) { close }
        _ { close }
    }
}";
    let mut calls = 0;
    let reply = suggest(source, |query| {
        assert!(query.contains("(declare-const shared A)"), "{query}");
        assert_eq!(
            query.contains("(declare-const local A)"),
            calls == 0,
            "{query}"
        );
        let argument = ["local", "shared", "local"][calls];
        calls += 1;
        Ok(observed("finish", argument))
    });
    assert_eq!(calls, 3, "{reply}");
    assert_eq!(reply["checked"], false);
    assert!(reply["proposal"].is_null(), "{reply}");
    let pages = reply["cases"].as_array().unwrap();
    assert_eq!(pages[0]["lines"], json!(["use finish(local)"]));
    assert_eq!(pages[1]["lines"], json!(["use finish(shared)"]));
    assert_eq!(pages[2]["name"], "_");
    assert_eq!(pages[2]["lines"], json!([]));
    assert!(pages[2]["preview_effects"].is_null());
}

#[test]
fn guard_origins_keep_source_order_past_nine_tests() {
    const TESTS: usize = 12;
    let predicates = (0..TESTS)
        .map(|index| format!("predicate P{index}()\n"))
        .collect::<String>();
    let arms = (0..TESTS)
        .map(|index| format!("    P{index} {{ close }}\n"))
        .collect::<String>();
    let source = format!(
        "{predicates}spec demo {{ false }}\nproof demo {{\n  cases {{\n{arms}    _ {{ close }}\n  }}\n}}"
    );
    let mut calls = 0;
    let reply = suggest(&source, |_| {
        calls += 1;
        Ok(Observation {
            output: "sat\n".into(),
            assertions: vec!["[]".into(); 3],
            ..Observation::default()
        })
    });
    assert_eq!(calls, TESTS + 1, "{reply}");
    let default = &reply["cases"][TESTS];
    assert_eq!(default["name"], "_");
    let guards = default["origins"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|origin| origin.as_str().unwrap().starts_with("Branch guard"))
        .cloned()
        .collect::<Vec<_>>();
    let expected = (1..=TESTS)
        .map(|index| json!(format!("Branch guard {index} · _")))
        .collect::<Vec<_>>();
    assert_eq!(guards, expected);
}
