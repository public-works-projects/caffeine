//! R-TERM-04 SCOPE-CLOSE. Bare closes discharge each active arm separately.
use caffeine_discovery::Observation;
use caffeine_front::service::{check_source, scope_source, suggest_source};
use serde_json::{Value, json};

const BASIS: &str = "data Nat = Z | S(Nat)
predicate P(Nat)
spec seed { P(Z) }
postulate seed
spec next(k: Nat) { P(S(k)) }
postulate next
spec step(k: Nat) { P(k) implies P(S(k)) }
postulate step";

fn check(source: &str) -> Value {
    serde_json::from_str(&check_source(source)).unwrap()
}

fn cursor(source: &str, offset: usize) -> Value {
    let reply: Value = serde_json::from_str(&scope_source(source, offset)).unwrap();
    assert_eq!(reply["status"], "scope", "{reply}");
    reply
}

fn source_point(source: &str, marker: &str) -> (usize, usize) {
    let prefix = &source[..source.find(marker).unwrap()];
    let line = prefix.bytes().filter(|byte| *byte == b'\n').count() + 1;
    let column = prefix.rsplit('\n').next().unwrap().chars().count() + 1;
    (line, column)
}

fn program(split: &str, left: &str, right: &str, outer: &str) -> String {
    let hypothesis = if split == "induction" { " with ih" } else { "" };
    format!(
        "{BASIS}
spec demo(n: Nat) {{ P(n) }}
proof demo {{
    {split} n {{
        Z {{
{left}        }}
        S(k){hypothesis} {{
{right}        }}
    }}
{outer}}}"
    )
}

#[test]
fn closes_cover_every_arm_by_either_local_or_outer_syntax() {
    for (split, use_right) in [("match", "use next(k)"), ("induction", "use step(k)")] {
        for (left, right, outer) in [
            (false, false, true),
            (true, false, true),
            (false, true, true),
            (true, true, false),
            (true, true, true),
            (true, false, false),
            (false, true, false),
            (false, false, false),
        ] {
            let local_left = if left { "            close\n" } else { "" };
            let local_right = if right { "            close\n" } else { "" };
            let outer_close = if outer { "    close\n" } else { "" };
            let src = program(
                split,
                &format!("            use seed\n{local_left}"),
                &format!("            {use_right}\n{local_right}"),
                outer_close,
            );
            let reply = check(&src);
            let expected = outer || (left && right);
            assert_eq!(reply["checked"], expected, "{src}\n{reply}");
            assert_eq!(reply["status"], if expected { "checked" } else { "open" });
        }
    }
}

#[test]
fn a_failing_arm_points_to_the_close_that_checks_it() {
    for (split, header) in [("match", "S(k) {"), ("induction", "S(k) with ih {")] {
        for local in [false, true] {
            let right = if local { "            close\n" } else { "" };
            let src = program(split, "            use seed\n", right, "    close\n");
            let reply = check(&src);
            assert_eq!(reply["status"], "open", "{src}\n{reply}");
            let error = &reply["error"];
            assert_eq!(error["case"], "S", "{src}\n{reply}");
            let marker = if local { "close" } else { header };
            let (line, column) = source_point(&src, marker);
            assert_eq!(error["line"], line, "{src}\n{reply}");
            assert_eq!(error["column"], column, "{src}\n{reply}");
        }
    }
}

#[test]
fn a_shared_close_never_pools_facts_across_arms() {
    let src = "data Nat = Z | S(Nat)
predicate P(Nat)
spec seed { P(Z) }
postulate seed
spec demo(n: Nat) { P(Z) }
proof demo {
    match n {
        Z {
            use seed
        }
        S(k) {
        }
    }
    close
}";
    let reply = check(src);
    assert_eq!(reply["status"], "open", "{reply}");
    assert_eq!(reply["error"]["case"], "S", "{reply}");
    let sibling = cursor(src, src.find("S(k) {").unwrap() + "S(k) {".len());
    assert_eq!(sibling["path"], json!(["S"]));
    assert_eq!(sibling["facts"], json!([]));
    let outer = cursor(src, src.rfind("close").unwrap() + "close".len());
    assert_eq!(outer["path"], json!([]));
    assert_eq!(outer["facts"], json!([]));
    assert_eq!(outer["goals"].as_array().unwrap().len(), 1, "{outer}");
}

#[test]
fn the_parent_cursor_crosses_the_outer_check_at_its_token_end() {
    for (split, use_right) in [("match", "use next(k)"), ("induction", "use step(k)")] {
        let src = program(
            split,
            "            use seed\n            close\n",
            &format!("            {use_right}\n"),
            "    close\n",
        );
        let start = src.rfind("close").unwrap();
        for offset in [start - 1, start, start + 2] {
            let pending = cursor(&src, offset);
            assert_eq!(pending["path"], json!([]), "{pending}");
            assert!(
                !pending["goals"].as_array().unwrap().is_empty(),
                "{split} at offset {offset} had already run the outer close: {pending}"
            );
        }
        let completed = cursor(&src, start + "close".len());
        assert_eq!(completed["path"], json!([]));
        assert_eq!(completed["goals"], json!([]), "{completed}");
        assert!(completed["error"].is_null(), "{completed}");
    }
}

#[test]
fn discovery_inserts_working_in_the_shared_arm_without_another_close() {
    let src = "data Nat = Z | S(Nat)
predicate P(Nat)
spec seed(n: Nat) { P(n) }
postulate seed
spec demo(n: Nat) { P(n) }
proof demo {
    allow seed
    match n {
        Z {
            use seed(Z)
            close
        }
        S(k) {
        }
    }
    close
}";
    let mut calls = 0;
    let reply: Value = serde_json::from_str(&suggest_source(src, |query| {
        calls += 1;
        assert!(query.contains("(not (P (S k)))"), "{query}");
        Ok(Observation {
            output: "unsat\n".into(),
            assertions: vec!["[]".into(); 3],
            events: vec!["requested (seed (S k))".into()],
            ..Observation::default()
        })
    }))
    .unwrap();
    assert_eq!(calls, 1, "{reply}");
    assert_eq!(reply["status"], "open", "{reply}");
    assert_eq!(reply["cases"][1]["name"], "S");
    assert_eq!(reply["cases"][1]["lines"], json!(["use seed(S(k))"]));
    let proposed = reply["proposal"]
        .as_str()
        .unwrap_or_else(|| panic!("{reply}"));
    let body = proposed
        .split_once("S(k) {")
        .unwrap()
        .1
        .split_once('}')
        .unwrap()
        .0;
    assert_eq!(body.trim(), "use seed(S(k))");
    assert_eq!(
        proposed
            .lines()
            .filter(|line| line.trim() == "close")
            .count(),
        2
    );
    assert_eq!(check(proposed)["checked"], true, "{proposed}");
}

#[test]
fn a_bare_close_refuses_following_steps_in_its_own_block() {
    for later in ["use seed", "allow seed", ".", "close P(Z)"] {
        let left = format!("            use seed\n            close\n            {later}\n");
        let local = program("match", &left, "            use next(k)\n", "    close\n");
        let outer = program(
            "match",
            "            use seed\n",
            "            use next(k)\n",
            &format!("    close\n    {later}\n"),
        );
        for src in [local, outer] {
            let reply = check(&src);
            assert_eq!(reply["status"], "input-error", "{src}\n{reply}");
            assert_eq!(reply["checked"], false);
        }
    }
}
