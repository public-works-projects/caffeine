#![forbid(unsafe_code)]

use caffeine_view::{check_source, tokens_json};
use serde_json::{Value, json};

const REFL: &str = include_str!("../../../examples/refl.caf");
const INVERSE: &str = include_str!("../../../examples/oneToOne.caf");
const ID: &str = "sort A
spec identity(x: A) { x = x }
proof identity {
    x = x by refl
    done
}";

fn check(source: &str) -> Value {
    serde_json::from_str(&check_source(source, source.rfind("done").unwrap())).unwrap()
}

fn slice<'a>(source: &'a str, range: &Value) -> &'a str {
    let n = |key: &str| range[key].as_u64().unwrap() as usize;
    &source[n("start")..n("end")]
}

#[test]
fn explicit_reflexivity_supports_both_derived_rules() {
    let doc = check(REFL);
    assert_eq!(doc["checked"], true, "{doc}");
    assert_eq!(doc["specs"][0]["postulates"], json!([]));
    assert_eq!(doc["specs"][1]["postulates"], json!([]));
    let facts = &doc["scope"]["facts"];
    assert_eq!(facts[1]["reason_kind"], "reflexivity");
    assert_eq!(facts[1]["reason"], "refl");
    assert_eq!(facts[1]["inputs"], json!([]));
    // The identity says nothing that the equation needs.
    assert_eq!(facts[2]["inputs"].as_array().unwrap().len(), 1);
    assert_eq!(slice(REFL, &facts[2]["inputs"][0]), "assume x = y");
    for line in ["f(f(x)) = f(f(x)) by refl", "x = x by refl"] {
        // The equation gives the next line without this one.
        let shorter = check(&REFL.replace(line, ""));
        assert_eq!(shorter["checked"], true, "{shorter}");
    }
}

#[test]
fn only_identical_sorted_terms() {
    assert_eq!(check(ID)["checked"], true);
    // `done` forces its goals, and this one is true by form.
    assert_eq!(check(&ID.replace("x = x by refl", ""))["checked"], true);
    for src in [
        REFL.replace("x = x by refl", "x = y by refl"),
        REFL.replace("x = x by refl", "f(x) = x by refl"),
        ID.replace("x = x by refl", "z = z by refl"),
        ID.replace("by refl", "by refl()"),
        ID.replace("sort A", "sort A\npredicate P(A)")
            .replace("x = x by refl", "P(x) by refl"),
        ID.replace("sort A", "sort A\npredicate P(A)")
            .replace("x = x by refl", "P(x) = P(x) by refl"),
    ] {
        let doc = check(&src);
        assert_eq!(doc["status"], "invalid", "{doc}");
    }
}

#[test]
fn one_to_one_uses_the_written_rule_and_equations() {
    let doc = check(INVERSE);
    assert_eq!(doc["checked"], true, "{doc}");
    assert_eq!(doc["specs"][0]["postulates"], json!(["undo"]));
    let facts = &doc["scope"]["facts"];
    for i in [3, 4] {
        assert_eq!(facts[i]["reason_kind"], "application");
        let inputs = facts[i]["inputs"].as_array().unwrap();
        assert_eq!(inputs.len(), 1);
        assert_eq!(inputs[0]["kind"], "rule");
        assert_eq!(
            slice(INVERSE, &inputs[0]),
            "postulate spec undo(x: A) { g(f(x)) = x }"
        );
    }
    // The cited equation first, then the line it changes.
    for (i, used) in [(2, &[0][..]), (5, &[3, 2]), (6, &[4, 5])] {
        let inputs = facts[i]["inputs"].as_array().unwrap();
        let inputs = inputs.iter().map(|input| slice(INVERSE, input));
        let used = used
            .iter()
            .map(|&id: &usize| slice(INVERSE, &facts[id]["span"]));
        assert!(inputs.eq(used), "{}", facts[i]);
    }
    // Only the two instances of the rule cannot be left out.
    for line in INVERSE.lines().filter(|line| line.contains(" by ")) {
        let status = if line.contains("undo") {
            "open"
        } else {
            "checked"
        };
        assert_eq!(
            check(&INVERSE.replace(line, ""))["status"],
            status,
            "{line}"
        );
    }
}

#[test]
fn unconditional_specialization_requires_earlier_admission_and_exact_arguments() {
    for src in [
        INVERSE.replace("by undo(a)", "by undo()"),
        INVERSE.replace("by undo(a)", "by undo(a, b)"),
        ID.replace("by refl", "by identity(x)"),
        ID.replace(
            "sort A",
            "sort A\nsort B\npostulate spec r(x: A, y: B) { x = x }",
        )
        .replace("by refl", "by r(x, x)"),
    ] {
        assert_eq!(check(&src)["status"], "invalid", "{src}");
    }
    let open = check(&INVERSE.replace("postulate spec", "spec"));
    assert_eq!(open["not_started"][0], "undo");
    assert_eq!(open["checked"], false);
    let wrong = check(&INVERSE.replace("by undo(a)", "by undo(b)"));
    assert_eq!(wrong["status"], "open");
    assert!(
        wrong["error"]["message"]
            .as_str()
            .unwrap()
            .contains("undo(b)")
    );
    let conditional = INVERSE.replace("{ g(f(x)) = x }", "{ x = x implies g(f(x)) = x }");
    assert_eq!(check(&conditional)["checked"], true);
    let conditional = INVERSE.replace("{ g(f(x)) = x }", "{ x = g(x) implies g(f(x)) = x }");
    assert_eq!(
        check(&conditional)["error"]["message"],
        "undo(a) needs a = g(a)"
    );
}

#[test]
fn unconditional_predicate_proofs_propagate_postulates() {
    let src = "sort A
predicate R(A, A)
postulate spec pair(x: A, y: A) { R(x, y) }
spec swap(x: A, y: A) { R(y, x) }
proof swap {
    R(y, x) by pair(y, x)
    done
}
spec again(x: A, y: A) { R(x, y) }
proof again {
    R(x, y) by swap(y, x)
    done
}";
    let doc = check(src);
    assert_eq!(doc["checked"], true, "{doc}");
    assert_eq!(doc["specs"][1]["postulates"], json!(["pair"]));
    assert_eq!(
        check(&src.replace("by swap(y, x)", "by swap(x, y)"))["status"],
        "open"
    );
}

#[test]
fn refl_is_special_only_as_a_bare_reason() {
    let src = "sort A
function k() -> A
spec refl(x: A) { x = x }
proof refl {
    x = x by refl
    done
}
spec another { k() = k() }
proof another {
    k() = k() by refl(k())
    done
}";
    let doc = check(src);
    assert_eq!(doc["checked"], true, "{doc}");
    assert_eq!(doc["scope"]["facts"][0]["reason_kind"], "application");
    let grouped = src.replace("by refl\n", "by ((refl))\n");
    assert_eq!(check(&grouped)["checked"], true);
    let call = grouped.replace("((refl))", "((refl()))");
    assert_eq!(check(&call)["status"], "invalid");
    let tokens: Value = serde_json::from_str(&tokens_json(src)).unwrap();
    assert_eq!(tokens["resolved"], true);
    let kinds: Vec<_> = tokens["tokens"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|t| {
            let n = |key: &str| t[key].as_u64().unwrap() as usize;
            let line = src.lines().nth(n("line")).unwrap();
            let start = n("start");
            (&line[start..start + n("length")] == "refl").then(|| t["kind"].as_str().unwrap())
        })
        .collect();
    assert_eq!(kinds, ["spec", "spec", "keyword", "spec"]);
}
