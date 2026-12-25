//! `assume` can open several paths, one for each part of a goal. A line is
//! asked on each of them, and so is every line of a block. The order in which
//! the parts are proved does not matter.
#![forbid(unsafe_code)]
use caffeine_view::check_source;
use serde_json::Value;

const HEAD: &str = "data N { Z, S(prev: N) }
predicate A predicate B predicate C predicate D predicate E predicate F
predicate P(N) predicate R(N)
function f(N) -> N
postulate spec ne { not E implies not D }
postulate spec b { (E and not D) implies B }
postulate spec o { B or E }
postulate spec af { A implies F }
postulate spec bc { B implies C }
postulate spec nec { (not E and not D) implies C }
postulate spec adf { (not D and A) implies F }
postulate spec dbe { not D implies (B iff E) }
postulate spec db { not D implies B }
postulate spec pz { P(Z) }
postulate spec ps(n: N) { P(n) implies P(S(n)) }
postulate spec rp(n: N) { (R(S(n)) and not D) implies P(S(n)) }
postulate spec down(n: N) { R(S(n)) implies R(n) }
";

fn run(params: &str, says: &str, body: &str) -> Value {
    let source = format!("{HEAD}spec s({params}) {{ {says} }}\nproof s {{\n{body}\nclose }}");
    let at = source.rfind("close").unwrap() + 5;
    serde_json::from_str(&check_source(&source, at)).unwrap()
}

type Half<'a> = (&'a str, &'a str);

// Two that have nothing to do with the second half, and one that shows
// there what the second half supposes.
const FIRST: [Half; 3] = [
    ("(A implies F)", "assume A\nF by af"),
    ("(not E implies not D)", "assume not E\nnot D by ne"),
    ("(A implies (B implies F))", "assume A\nassume B\nF by af"),
];

#[track_caller]
fn checks(params: &str, says: &str, body: &str) {
    let doc = run(params, says, body);
    assert_eq!(doc["checked"], true, "{says}\n{body}\n{}", doc["error"]);
}

#[track_caller]
fn both_orders(params: &str, start: &str, (says, body): Half) {
    checks(params, says, &format!("{start}{body}"));
    for (first, lines) in FIRST {
        let whole = format!("{first} and {says}");
        checks(params, &whole, &format!("{start}{body}\n{lines}"));
        checks(params, &whole, &format!("{start}{lines}\n{body}"));
        let twice = format!("{first} and {says} and (C implies C)");
        checks(params, &twice, &format!("{start}{lines}\nassume C\n{body}"));
    }
}

#[test]
fn a_block_stands_on_every_open_path() {
    for body in [
        "if E { B by b }\nB or E by o\nB by B or E",
        "B or E by o\ncases { B { } E { B by b } }",
        "B or E by o\ncases { B { } E { B by b } }\nB by B or E",
        "B or E by o\nif E { B by b } else { B by B or E }",
        "B or E by o\nif E { if A { B by b } else { B by b } } else { B by B or E }",
        "B or E by o\nif E { if A { not D by not D\nB by b } else { B by b } }\nB by B or E",
        // The path only shows an implication. The heading opens it.
        "E implies B by b\nif E { B by B }\nB or E by o\nB by B or E",
        "B iff E by dbe\nB or E by o\nif E { unpack E iff B\nB by E }\nB by B or E",
        "if A { B by db\nunrestrict B }",
        "if E { A implies F by adf\nassume A\nF by A }\nB by db",
        "if E { A implies B by b\nassume A\nB by A }\nB by db",
    ] {
        both_orders(
            "",
            "",
            ("(not D implies B)", &format!("assume not D\n{body}")),
        );
    }
}

#[test]
fn the_cases_can_be_cited_on_every_path() {
    for body in [
        "if E { B by b\nC by bc } else { C by nec }",
        "if E { B by b\nC by bc } else { C by nec }\nC by E or not E",
        "cases { E { B by b\nC by bc } not E { C by nec } }\nC by E or not E",
        "cases { E { B by b } not E { C by nec } }\nB implies C by bc\nC by E or not E",
    ] {
        both_orders(
            "",
            "",
            ("(not D implies C)", &format!("assume not D\n{body}")),
        );
    }
}

#[test]
fn two_suppositions_on_one_path() {
    for body in [
        "if E { B by b }\nB or E by o\nB by B or E",
        "B or E by o\ncases { E { B by b } B { } }",
        "B or E by o\ncases { E { B by b } B { } }\nB by E or B",
    ] {
        let says = "(F implies (not D implies B))";
        both_orders("", "", (says, &format!("assume F\nassume not D\n{body}")));
        let says = "(not D implies (F implies B))";
        both_orders("", "", (says, &format!("assume not D\nassume F\n{body}")));
    }
}

#[test]
fn values_names_and_equations() {
    let says = "((R(n) and not D) implies P(n))";
    for body in [
        "match n { Z { P(n) by pz } S(k) { P(n) by rp(k) } }",
        "match n { Z { P(n) by pz } S(k) { R(S(k)) by R(n)\nP(S(k)) by rp(k)\nP(n) by P(S(k)) } }",
        "if n = Z { P(n) by pz } else { P(n) by rp(prev(n)) }",
    ] {
        both_orders(
            "n: N",
            "",
            (says, &format!("assume R(n) and not D\n{body}")),
        );
    }
    let says = "((n = m and P(n)) implies P(m))";
    for body in [
        "if E { P(m) by P(n) } else { P(m) by n = m }",
        "if E { f(n) = f(m) by n = m\nP(m) by P(n) } else { P(m) by P(n) }",
    ] {
        let body = format!("assume n = m and P(n)\n{body}");
        both_orders("n: N, m: N", "", (says, &body));
    }
}

// Only the supposition says that m is smaller than n.
#[test]
fn a_use_gets_smaller_by_what_a_path_supposes() {
    let says = "(A implies F) and (n = S(m) implies (A implies F))";
    let first = "assume A\nF by af";
    for block in [
        "assume n = S(m)\nif E { A implies F by s(m, m) } else { A implies F by s(m, m) }",
        "assume n = S(m)\nif E { if B { A implies F by s(m, m) } }\nA implies F by af",
    ] {
        checks(
            "n: N, m: N",
            says,
            &format!("decreases n\n{block}\n{first}"),
        );
        checks(
            "n: N, m: N",
            says,
            &format!("decreases n\n{first}\n{block}"),
        );
    }
    let block = "if E { A implies F by s(m, m) }\nassume A\nF by af";
    let doc = run("n: N, m: N", says, &format!("decreases n\n{block}"));
    assert_ne!(doc["checked"], true);
}

// A path never lends its supposition to another one or to the branch.
#[test]
fn a_supposition_stays_on_its_path() {
    let two = "(A implies F) and (not D implies B)";
    for (says, body) in [
        (
            "(A implies F) and B",
            "assume A\nF by af\nif E { B by b }\nB or E by o\nB by B or E",
        ),
        (
            "(A implies B) and (not D implies B)",
            "assume A\nassume not D\nB or E by o\nif E { B by b } else { B by B or E }",
        ),
        (
            two,
            "assume A\nassume not D\nB or E by o\nif E { unrestrict B }",
        ),
        (
            "(A implies F) and (not D implies F)",
            "assume A\nassume not D\nif E { F by af } else { F by af }",
        ),
    ] {
        let doc = run("", says, body);
        assert_ne!(doc["checked"], true, "{says}\n{body}");
    }
}

// A branch supposes the paths again only when one of its lines needs them.
#[test]
fn lines_that_need_no_path_cost_nothing_more() {
    let many = |line: &str| {
        let heads: String = (0..60).map(|i| format!("predicate H{i}\n")).collect();
        let says: Vec<_> = (0..60).map(|i| format!("(H{i} implies B)")).collect();
        let opened: String = (0..60).map(|i| format!("assume H{i}\n")).collect();
        let blocks = format!("if E {{\n{line}\nE by E\n}}\n").repeat(60);
        let says = says.join(" and ");
        format!(
            "{HEAD}{heads}postulate spec all {{ B }}\nspec s {{ {says} }}\nproof s {{\n{opened}{blocks}B by all\nclose }}"
        )
    };
    let source = many("E by E");
    let at = source.rfind("close").unwrap();
    let doc: Value = serde_json::from_str(&check_source(&source, at)).unwrap();
    assert_eq!(doc["checked"], true, "{}", doc["error"]);
    // One for each path and one for each branch, beside the root.
    assert_eq!(
        doc["scope"]["tree"]["scopes"].as_array().unwrap().len(),
        121
    );
}
