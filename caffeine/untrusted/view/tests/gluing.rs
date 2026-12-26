//! `proof valid f(a, b)`: the steps of a function agree. `proof total f(a, b)`:
//! they leave nothing out. Whole examples stand under `tests/gluing`.
#![forbid(unsafe_code)]
use caffeine_view::check_source;
use serde_json::{Value, json};
use std::path::{Path, PathBuf};

fn folder(name: &str) -> PathBuf {
    let tests = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests");
    tests.join(name)
}

fn example(name: &str) -> String {
    std::fs::read_to_string(folder("gluing").join(name)).unwrap()
}

fn run(source: &str) -> Value {
    serde_json::from_str(&check_source(source, 0)).unwrap()
}

fn row<'d>(rows: &'d Value, key: &str, name: &str) -> &'d Value {
    let mut rows = rows.as_array().unwrap().iter();
    rows.find(|row| row[key] == name).unwrap()
}

// Whoever uses a step rests on what stands behind the proofs, and the
// function says so too.
#[test]
fn a_postulate_behind_a_proof_is_shown() {
    for (name, wanted) in [
        ("max.caf", json!([])),
        ("proof-postulated.caf", json!(["leAgree"])),
        ("proof-rests-on-a-postulate.caf", json!(["less"])),
    ] {
        let doc = run(&example(name));
        assert_eq!(doc["checked"], true, "{name}");
        assert_eq!(row(&doc["specs"], "name", "tie")["postulates"], wanted);
        let max = row(&doc["defined"], "name", "max");
        assert_eq!(max["postulates"], wanted);
        assert_eq!(max["valid"], json!(["valid max"]));
        assert_eq!(max["total"], "total max");
        assert_eq!(max["gaps"], json!([]));
    }
    // A step that is cited by the name of its function.
    let doc = run(&example("named-by-the-function.caf"));
    let own = row(&doc["specs"], "name", "s");
    assert_eq!(own["postulates"], json!(["some"]));
}

// Without the proof there is no function, and no proof that uses it counts.
#[test]
fn without_the_proof_there_is_no_function() {
    for name in ["proof-missing.caf", "proof-unfinished.caf"] {
        let doc = run(&example(name));
        assert_eq!(doc["checked"], false);
        let named = doc["definitions"].as_array().unwrap();
        assert!(!named.contains(&json!("max")), "{name}");
        let tie = row(&doc["proofs"], "spec", "tie");
        assert_eq!(tie["status"], "waiting");
        assert_eq!(tie["waits"], json!(["valid max"]));
    }
}

#[test]
fn the_name_of_a_step_is_right_after_by() {
    let source = example("named-by-the-function.caf");
    let source = source.replace("by P(x)\n    done", "by A(x) or P(x)\n    done");
    let doc = run(&source);
    let message = doc["error"]["message"].as_str().unwrap();
    assert_eq!(message, "Write `P` directly after `by`");
}

// An input that nothing answers is allowed, and the definition names it.
#[test]
fn a_proof_that_nothing_is_left_out_is_wanted_once_it_is_begun() {
    let doc = run(&example("compare.caf"));
    assert_eq!(doc["checked"], true);
    let compare = row(&doc["defined"], "name", "compare");
    assert!(compare["total"].is_null());
    assert_eq!(compare["gaps"].as_array().unwrap().len(), 1);
    // Whatever uses the function waits for it.
    let max = example("max.caf");
    let start = max.find("proof total").unwrap();
    let broken = format!("{}proof total max(a, b) {{\n    done\n}}\n", &max[..start]);
    let doc = run(&broken);
    let tie = row(&doc["proofs"], "spec", "tie");
    assert_eq!(tie["status"], "waiting");
    assert_eq!(tie["waits"], json!(["total max"]));
    assert_eq!(row(&doc["proofs"], "spec", "leAgree")["checked"], true);
    assert_eq!(doc["status"], "open");
    let max = row(&doc["defined"], "name", "max");
    assert!(max["total"].is_null() && max["waits"] == json!([]));
    assert_eq!(max["gaps"].as_array().unwrap().len(), 1);
    assert_eq!(max["unfinished"], json!(["total max"]));
}

const THROUGH: &str = "data N { Z, S(prev: N) }
function down(n: N) -> N
function next(n: N) -> N
def spec downZ { down(Z) = Z }
def spec nextIs(n: N) { next(n) = S(down(n)) }
spec helper { down(Z) = Z }
proof helper { down(Z) = Z by downZ
done }
proof total down(n) { down(Z) = Z by helper
}
spec one(n: N) { next(n) = S(down(n)) }
proof one { next(n) = S(down(n)) by nextIs(n)
done }
spec two(n: N) { next(n) = S(down(n)) or n = Z }
proof two { next(n) = S(down(n)) by one(n)
done }
spec three { down(Z) = Z or Z = Z }
proof three { down(Z) = Z by helper
done }
spec other(n: N) { n = n }
proof other { n = n by refl
done }";

// It runs through definitions and proofs. What the proof itself uses does not
// wait, but whoever else uses that does.
#[test]
fn whatever_uses_the_function_waits() {
    let doc = run(THROUGH);
    let status = |name: &str| &row(&doc["proofs"], "spec", name)["status"];
    assert_eq!(status("total down"), "open");
    for name in ["helper", "other"] {
        assert_eq!(status(name), "checked", "{name}");
    }
    for name in ["one", "two", "three"] {
        assert_eq!(status(name), "waiting", "{name}");
        let own = row(&doc["proofs"], "spec", name);
        assert_eq!(own["unfinished"], json!(["total down"]));
    }
    for name in ["down", "next"] {
        let own = row(&doc["defined"], "name", name);
        assert_eq!(own["unfinished"], json!(["total down"]));
    }
    // Without such a proof the gap has a name, and nobody waits.
    let start = THROUGH.find("proof total").unwrap();
    let end = THROUGH.find("spec one").unwrap();
    let doc = run(&format!("{}{}", &THROUGH[..start], &THROUGH[end..]));
    assert_eq!(doc["checked"], true, "{}", doc["error"]);
    let down = row(&doc["defined"], "name", "down");
    assert_eq!(down["gaps"].as_array().unwrap().len(), 1);
}

// Nobody rests on what stands behind it.
#[test]
fn a_proof_that_is_not_needed_does_not_count() {
    let doc = run(&example("not-needed.caf"));
    assert_eq!(doc["checked"], true);
    let f = row(&doc["defined"], "name", "f");
    assert_eq!(f["spare"], json!(["valid f", "total f"]));
    assert!(f["valid"].is_null());
    assert_eq!(row(&doc["specs"], "name", "s")["postulates"], json!([]));
}

#[test]
fn the_first_line_of_such_a_proof() {
    let source = example("max.caf");
    for (line, wanted) in [
        (
            "proof valid max(a)",
            "`max` has 2 inputs, and this line gives names to 1",
        ),
        (
            "proof valid max",
            "`max` has 2 inputs, and this line gives names to 0",
        ),
        ("proof valid max(a, _)", "Give this input a name"),
        (
            "proof valid most(a, b)",
            "No function or predicate has the name `most`",
        ),
        (
            "proof valid  max(a, b)",
            "Write `proof valid max` with one space between them",
        ),
        (
            "proof total max(a, b)",
            "There are two proofs of `total max`",
        ),
    ] {
        let doc = run(&source.replace("proof valid max(a, b)", line));
        let message = doc["error"]["message"].as_str().unwrap();
        assert_eq!(message, wanted, "{line}");
    }
    // Nothing can cite it, and a spec may have such a name.
    let doc = run(&source.replace("by leAgree(a, b)\n    done", "by valid max(a, b)\n    done"));
    assert_eq!(doc["checked"], false);
    let own = "\nspec valid { Z = Z }\nproof valid { Z = Z by refl\ndone }\n";
    assert_eq!(run(&(source + own))["checked"], true);
}

// `.. prove it:` and a proof with gaps, done as it says. What it asks for is
// assumed, to see that it is all that lacks.
fn followed(source: &str, message: &str) -> Option<String> {
    let frame = message.split_once(" prove it:\n")?.1;
    let (head, body) = frame.trim_start().split_once('\n')?;
    let (function, names) = head.split_once('(').unwrap_or((head, ") {"));
    let function = function.trim_end_matches(" {").rsplit(' ').next()?;
    let names = names.trim_end_matches(") {");
    // The types stand on the line of the function.
    let start = ["function", "predicate"].iter().find_map(|word| {
        let start = format!("{word} {function}");
        let mut all = source.match_indices(&start);
        all.find_map(|(at, start)| {
            let rest = &source[at + start.len()..];
            (!rest.starts_with(|c: char| c.is_alphanumeric() || c == '_')).then_some(rest)
        })
    });
    let inputs = start.unwrap().strip_prefix('(');
    let types = inputs.map_or("", |rest| rest.split_once(')').unwrap().0);
    let types = types.split(',').map(|one| one.rsplit(':').next().unwrap());
    let params: Vec<_> = names
        .split(", ")
        .zip(types)
        .map(|(name, sort)| format!("{name}: {sort}"))
        .collect();
    let given = |list: &str| match names.is_empty() {
        true => String::new(),
        false => format!("({list})"),
    };
    let (mut next, mut guard, mut count) = (format!("{head}\n"), String::new(), 0);
    let mut assumed = String::new();
    for line in body.lines() {
        let text = line.trim();
        if let Some(own) = text.strip_prefix("assume ") {
            guard = format!("({own}) implies ");
        } else if let Some(own) = text.strip_prefix("if ") {
            guard = format!("({}) implies ", own.trim_end_matches(" {"));
        }
        next += &match text.strip_suffix(" by ..") {
            Some(claim) => {
                count += 1;
                let name = format!("{}{function}{count}", &head[6..11]);
                let params = given(&params.join(", "));
                assumed += &format!("postulate spec {name}{params} {{ {guard}({claim}) }}\n");
                format!("{claim} by {name}{}\n", given(names))
            }
            None => format!("{line}\n"),
        };
    }
    Some(format!("{source}\n{assumed}{next}"))
}

#[test]
fn what_a_message_asks_for_is_enough() {
    let mut followed_to_the_end = 0;
    for folder in ["def-spec", "gluing"].map(folder) {
        for file in std::fs::read_dir(folder).unwrap() {
            let path = file.unwrap().path();
            if path.extension().is_none_or(|kind| kind != "caf") {
                continue;
            }
            let mut source = std::fs::read_to_string(&path).unwrap();
            for step in 0..20 {
                let doc = run(&source);
                let message = doc["error"]["message"].as_str().unwrap_or_default();
                let Some(next) = followed(&source, message) else {
                    let again = step > 0 && message.contains("does not follow that they agree");
                    assert!(!again, "{}: {message}\n{source}", path.display());
                    followed_to_the_end += usize::from(step > 0 && doc["checked"] == true);
                    break;
                };
                assert_ne!(step, 19, "{}: {message}", path.display());
                source = next;
            }
        }
    }
    assert!(followed_to_the_end > 5, "{followed_to_the_end}");
}

// The declarations and proofs of a file, each with all its lines.
fn items(source: &str) -> Vec<String> {
    let words = [
        "function ",
        "predicate ",
        "sort ",
        "data ",
        "spec ",
        "def ",
        "postulate ",
        "proof ",
    ];
    let mut items: Vec<String> = vec![];
    for line in source.lines().filter(|line| !line.starts_with("//")) {
        if words.iter().any(|word| line.starts_with(word)) {
            items.push(String::new());
        }
        if let Some(item) = items.last_mut() {
            *item += line;
            item.push('\n');
        }
    }
    items
}

// Where something stands makes no difference.
#[test]
fn no_order_lets_two_functions_vouch_for_each_other() {
    let mut seed = 5_u64;
    let mut next = |n: usize| {
        seed = seed.wrapping_mul(0x5851_F42D_4C95_7F2D).wrapping_add(11);
        (seed >> 33) as usize % n
    };
    for name in [
        "vouch-for-each-other.caf",
        "vouch-through-a-third.caf",
        "vouch-by-the-line-of-another.caf",
        "vouch-by-the-name-of-the-function.caf",
        "proof-rests-on-the-function-through-another.caf",
        "max.caf",
    ] {
        let mut items = items(&example(name));
        for _ in 0..400 {
            for at in (1..items.len()).rev() {
                items.swap(at, next(at + 1));
            }
            let source = items.concat();
            let checked = run(&source)["checked"] == true;
            assert_eq!(checked, name == "max.caf", "{source}");
        }
    }
}

// Split on forms only: the number of conditions makes no more lines.
#[test]
fn a_gap_has_one_line_for_each_form() {
    let gaps = |src: &str| run(src)["defined"][0]["gaps"].clone();
    let steps = "`s1`, `s2`, `s3`, `s4`, `s5`, `s6`, `s7`, `s8`";
    assert_eq!(
        gaps(&example("gap-of-eight-steps.caf")),
        json!([format!("`f(_)` where none of {steps} applies")])
    );
    // No condition at all, however deep the forms are.
    let last = format!("`g({}_{})`", "S(".repeat(14), ")".repeat(14));
    let doc = run(&example("gap-below-fourteen-forms.caf"));
    assert_eq!(doc["defined"][0]["gaps"], json!([last]));
    assert_eq!(doc["defined"][0]["unsure"], json!([]));
    // Only the steps that could apply at a form are named there. Those that
    // leave nothing out together make no gap.
    let head = "sort N data C { X, Y, Z } predicate P(N) predicate Q(N) predicate R(N)
        function f(C, N) -> C
        def spec a(n: N) { P(n) implies f(X, n) = X }
        def spec b(n: N) { P(n) and Q(n) and R(n) implies f(Y, n) = X }
        def spec c(n: N) { not P(n) implies f(X, n) = X }
        def spec d(n: N) { P(n) and not Q(n) implies f(Z, n) = X }
        def spec e(k: C, n: N) { P(n) and not R(n) and Q(n) implies f(k, n) = X }";
    assert_eq!(
        gaps(head),
        json!([
            "`f(Y, _)` where none of `b`, `e` applies",
            "`f(Z, h)` if `not (P(h) and not Q(h)) and not (P(h) and not R(h) and Q(h))`"
        ])
    );
    // What is to be shown has the same shape.
    let total = format!("{head} proof total f(k, n) {{ done }}");
    let doc = run(&total);
    let message = doc["error"]["message"].as_str().unwrap();
    let wanted = "k is Y implies (P(n) and Q(n) and R(n) or P(n) and Q(n) and not R(n))";
    assert!(message.contains(wanted), "{message}");
}

// Every value that a condition speaks of stands in the pattern.
#[test]
fn a_gap_is_named_in_the_words_of_its_pattern() {
    for (name, wanted) in [
        ("only-where-equal", vec!["`f(S(c), b)` if `S(c) = b`"]),
        (
            "names-of-two-inputs",
            vec!["`f(a, b)` if `not Q(a) and not Q(b)`"],
        ),
        (
            "names-of-parts",
            vec![
                "`f(Z)` if `not Q(Z)`",
                "`f(S(Z))` if `not Q(S(Z))`",
                "`f(S(S(k)))` if `g(k) is Z and not Q(S(S(k)))`",
            ],
        ),
    ] {
        let doc = run(&example(&format!("gap-{name}.caf")));
        assert_eq!(doc["defined"][0]["gaps"], json!(wanted), "{name}");
    }
    // The names in the line of the function come first.
    let doc = run("sort N predicate Q(N) function f(low: N, high: N) -> N
        def spec s(a: N, b: N) { Q(b) implies f(a, b) = a }");
    let gaps = &doc["defined"][0]["gaps"];
    assert_eq!(*gaps, json!(["`f(_, high)` if `not Q(high)`"]));
}

// What `total f(..)` says without a proof is in the reply, for the finder.
#[test]
fn what_the_checker_sees_can_be_cited() {
    let doc = run(&example("cite-total-seen-by-the-checker.caf"));
    let half = row(&doc["defined"], "name", "half");
    assert_eq!(half["covers"]["inputs"], json!(["a"]));
    let says = "a is Z or a is S and prev(a) is S or a is S and prev(a) is Z";
    assert_eq!(half["covers"]["statement"], says);
    let doc = run(&example("cite-total-of-an-open-function.caf"));
    let max = row(&doc["defined"], "name", "max");
    assert!(max["covers"].is_null());
}
