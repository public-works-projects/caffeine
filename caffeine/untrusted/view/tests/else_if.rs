//! `else if`, and what a long list of conditions says of a forgotten one.
#![forbid(unsafe_code)]
use caffeine_view::check_source;
use serde_json::{Value, json};

const HEAD: &str = "data N { Z, S(prev: N) }
predicate R(N) predicate Q()
function g(N) -> N
";

fn run(src: &str) -> Value {
    let src = format!("{HEAD}{src}");
    serde_json::from_str(&check_source(&src, src.len())).unwrap()
}

#[track_caller]
fn checks(src: &str) -> Value {
    let doc = run(src);
    assert_eq!(doc["checked"], true, "{src}\n{}", doc["error"]);
    doc
}

#[track_caller]
fn refused(src: &str, message: &str) {
    let doc = run(src);
    assert_ne!(doc["checked"], true, "{src}");
    let error = doc["error"]["message"].as_str().unwrap();
    assert!(error.contains(message), "{src}\n{error}");
}

fn proof(params: &str, says: &str, body: &str) -> String {
    format!("spec s({params}) {{ {says} }} proof s {{ {body}\ndone }}")
}

#[test]
fn else_if_is_an_if_in_an_else() {
    let same = |chain: &str, nested: &str| {
        let [one, other] = [chain, nested].map(run);
        let said = |doc: &Value| {
            let specs = doc["specs"].as_array().into_iter().flatten();
            let specs: Vec<_> = specs.map(|spec| spec["statement"].clone()).collect();
            let message = doc["error"]["message"].clone();
            (
                doc["checked"].clone(),
                specs,
                message,
                doc["defined"].clone(),
            )
        };
        assert_eq!(said(&one), said(&other), "{chain}");
        one
    };
    let head = "function f(N) -> N predicate P";
    let def = |rest: &str| format!("{head} def spec f(n: N) {{ if P {{ f(n) = Z }} {rest} }}");
    let (chain, nested) = (
        "else if R(n) { f(n) = n } else { f(n) = S(n) }",
        "else { if R(n) { f(n) = n } else { f(n) = S(n) } }",
    );
    let doc = same(&def(chain), &def(nested));
    assert_eq!(doc["checked"], true);
    // Without a last `else` something is left open, or the block is refused.
    let (chain, nested) = (
        "else if R(n) { f(n) = n } else { }",
        "else { if R(n) { f(n) = n } else { } }",
    );
    let doc = same(&def(chain), &def(nested));
    assert_eq!(
        doc["defined"][0]["gaps"],
        json!(["`f(a)` if `not P and not R(a)`"])
    );
    same(
        &def("else if R(n) { f(n) = n }"),
        &def("else { if R(n) { f(n) = n } }"),
    );
    // In a proof, and with a mistake in the middle of it.
    for line in ["f(n) = n by f(n)", "f(n) = Z by f(n)"] {
        let full = def("else if R(n) { f(n) = n } else { f(n) = S(n) }");
        let proof = |rest: &str| {
            format!(
                "{full} spec s(n: N) {{ Q or not Q }} proof s {{ if P {{ f(n) = Z by f(n) }} {rest} Q or not Q by lem(Q)\ndone }}"
            )
        };
        let last = "else { f(n) = S(n) by f(n) }";
        let chain = format!("else if R(n) {{ {line} }} {last}\n");
        let nested = format!("else {{ if R(n) {{ {line} }} {last} }}\n");
        let doc = same(&proof(&chain), &proof(&nested));
        assert_eq!(doc["checked"], line.contains("f(n) = n by"));
    }
}

// The first condition of the way there that is not known.
#[test]
fn a_forgotten_condition_is_named() {
    let def = "function f(N) -> N predicate P def spec f(n: N) { if P { f(n) = Z } else if Q { f(n) = n } else if R(n) { f(n) = S(n) } else { } }";
    let ask = |known: &str| {
        let body = format!("assume {known}\nf(n) = S(n) by f(n)");
        format!(
            "{def} {}",
            proof("n: N", &format!("{known} implies f(n) = S(n)"), &body)
        )
    };
    checks(&ask("not P and not Q and R(n)"));
    checks(&ask("not (P or Q) and R(n)"));
    refused(&ask("not Q and R(n)"), "f(n) needs not P");
    refused(&ask("not P and R(n)"), "f(n) needs not Q");
    refused(&ask("not P and not Q"), "f(n) needs R(n)");
    refused(&ask("not (P or Q)"), "f(n) needs R(n)");
}

// Each case of a long definition can be cited, for what its own conditions
// cost.
#[test]
fn a_function_with_many_cases_can_be_used() {
    const CASES: usize = 40;
    let each = |of: &dyn Fn(usize) -> String, with: &str| {
        let all: Vec<_> = (0..CASES).map(of).collect();
        all.join(with)
    };
    let head = each(
        &|at| format!("predicate Q{at}(N) function c{at}(N) -> N"),
        "\n",
    );
    for value in [|at: usize| format!("c{at}(a)"), |_| "a".to_owned()] {
        let chain = each(
            &|at| format!("if Q{at}(a) {{ f(a) = {} }}", value(at)),
            " else ",
        );
        let head = format!(
            "{head}\nfunction last(N) -> N function f(a: N) -> N
             def spec r(a: N) {{ {chain} else {{ f(a) = last(a) }} }}\n"
        );
        for case in [0, 1, CASES / 2, CASES - 1, CASES] {
            let known = (0..case).map(|at| format!("not Q{at}(a)"));
            let known = known.chain((case < CASES).then(|| format!("Q{case}(a)")));
            let known = known.collect::<Vec<_>>().join(" and ");
            let answer = match case {
                CASES => "last(a)".to_owned(),
                _ => value(case),
            };
            let says = format!("{known} implies f(a) = {answer}");
            for proof in [
                format!("assume {known}\nf(a) = {answer} by r(a)"),
                format!("{says} by r(a)"),
            ] {
                let source =
                    format!("{head}spec s(a: N) {{ {says} }}\nproof s {{\n{proof}\ndone }}");
                let doc = run(&source);
                assert_eq!(doc["checked"], true, "{case}: {}", doc["error"]);
                // Not where the case is another one.
                let wrong = proof.replace(&format!("= {answer} by"), "= c1(c1(a)) by");
                let doc = run(&source.replace(&proof, &wrong));
                assert_eq!(doc["checked"], false, "{case}");
            }
        }
    }
}
