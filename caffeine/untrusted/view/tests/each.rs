//! Each proof has its own answer and its own work.
#![forbid(unsafe_code)]
use caffeine_view::{check_source, inspection, record_source};
use serde_json::{Value, json};

const HEAD: &str = "predicate A predicate B
postulate spec a { A }
spec one { A } spec two { A } spec three { A } spec four { A }
";

fn run(src: &str) -> Value {
    serde_json::from_str(&check_source(src, src.len())).unwrap()
}

fn proof(name: &str, by: &str) -> String {
    format!("proof {name} {{ A by {by}\ndone }}\n")
}

/// The answer of each proof, in the order of the file.
fn answers(doc: &Value) -> Vec<(&str, &str)> {
    let rows = doc["proofs"].as_array().unwrap().iter();
    let rows = rows.map(|row| {
        assert_eq!(row["checked"] == true, row["status"] == "checked");
        let failed = !matches!(row["status"].as_str(), Some("checked" | "waiting"));
        assert_eq!(failed, !row["error"].is_null());
        let word = |key: &str| row[key].as_str().unwrap();
        (word("spec"), word("status"))
    });
    rows.collect()
}

fn proved(doc: &Value) -> Vec<&str> {
    let specs = doc["specs"].as_array().unwrap().iter();
    specs.map(|spec| spec["name"].as_str().unwrap()).collect()
}

#[test]
fn a_mistake_stops_only_its_own_proof() {
    let bad = proof("two", "B");
    let good = [proof("one", "a"), proof("three", "a"), proof("four", "one")];
    let src = format!("{HEAD}{}{bad}{}{}", good[0], good[1], good[2]);
    let doc = run(&src);
    let all = [
        ("one", "checked"),
        ("two", "invalid"),
        ("three", "checked"),
        ("four", "checked"),
    ];
    let status = doc["status"].as_str().unwrap();
    let all = all.map(|(name, word)| (name, if name == "two" { status } else { word }));
    assert_eq!(answers(&doc), all);
    assert_eq!(proved(&doc), ["one", "three", "four"]);
    assert_eq!(doc["checked"], false);
    assert_eq!(doc["error"], doc["proofs"][1]["error"]);
    let at = doc["error"]["span"]["start"].as_u64().unwrap() as usize;
    assert!(src[at..].starts_with("A by B"));
    assert!(doc["stopped"].is_null());
    assert!(record_source(&src).is_err());
    // The error is the one of the file cut off behind the broken proof.
    assert_eq!(
        run(&format!("{HEAD}{}{bad}", good[0]))["error"],
        doc["error"]
    );
}

#[test]
fn what_rests_on_a_broken_proof_waits_for_it() {
    // Read once, and read twice.
    for data in ["", "data N { Z }\n"] {
        for broken in [proof("one", "B"), "proof one { done }\n".into()] {
            let steps = [
                proof("two", "one"),
                proof("three", "two"),
                proof("four", "a"),
            ];
            let src = format!("{data}{HEAD}{broken}{}", steps.concat());
            let doc = run(&src);
            let words: Vec<_> = answers(&doc).into_iter().map(|row| row.1).collect();
            assert_eq!(words[1..], ["waiting", "waiting", "checked"], "{doc}");
            assert_eq!(doc["proofs"][1]["waits"], json!(["one"]));
            assert_eq!(doc["proofs"][2]["waits"], json!(["two"]));
            for at in [1, 2] {
                assert_eq!(doc["proofs"][at]["unfinished"], json!(["one"]));
            }
            assert_eq!(proved(&doc), ["four"]);
        }
    }
    // A mistake of its own counts first.
    let doc = run(&format!(
        "{HEAD}{}{}",
        proof("one", "B"),
        proof("two", "one, B")
    ));
    assert!(!doc["proofs"][1]["error"].is_null(), "{doc}");
    // Another proof of the same statement carries it.
    let both = [proof("one", "B"), proof("one", "a"), proof("two", "one")].concat();
    assert_eq!(proved(&run(&format!("{HEAD}{both}"))), ["one", "two"]);
    // But each proof has its own answer.
    let both = [proof("one", "B"), proof("two", "a"), proof("two", "one")].concat();
    let doc = run(&format!("{HEAD}{both}"));
    assert_eq!(doc["proofs"][1]["status"], "checked");
    assert_eq!(doc["proofs"][2]["unfinished"], json!(["one"]));
    assert_eq!(doc["proofs"][2]["checked"], false);
    // Nothing leans on itself by way of a broken proof.
    let circle = [proof("one", "B"), proof("two", "one"), proof("one", "two")].concat();
    let doc = run(&format!("{HEAD}{circle}"));
    assert_eq!(proved(&doc), Vec::<&str>::new());
    assert!(!doc["proofs"][2]["error"].is_null(), "{doc}");
}

const GROUP: &str = "data N { Z, S(prev: N) }
predicate P(N) predicate Q(N)
postulate spec z(n: N) { P(Z) and Q(Z) }
postulate spec pq(n: N) { Q(n) implies P(S(n)) }
postulate spec qp(n: N) { P(n) implies Q(S(n)) }
spec allP(n: N) { P(n) }
spec allQ(n: N) { Q(n) }
spec user { P(Z) }
spec alone { P(Z) }
proof allP { decreases n
match n { Z { P(n) by z(n) } S(k) { Q(k) by allQ(k)
P(n) by pq(k) } }
done }
proof allQ { decreases n
match n { Z { Q(n) by z(n) } S(k) { P(k) by allP(k)
Q(n) by qp(k) } }
done }
proof user { P(Z) by allP(Z)
done }
proof alone { P(Z) by z(Z)
done }
";

#[test]
fn a_group_with_a_broken_member_is_not_finished() {
    assert_eq!(run(GROUP)["checked"], true);
    let doc = run(&GROUP.replace("Q(n) by qp(k)", "Q(n) by pq(k)"));
    let words: Vec<_> = answers(&doc).into_iter().map(|row| row.1).collect();
    assert_eq!(
        [words[0], words[2], words[3]],
        ["waiting", "waiting", "checked"]
    );
    for at in [0, 2] {
        assert_eq!(doc["proofs"][at]["unfinished"], json!(["allQ"]));
    }
    assert_eq!(proved(&doc), ["alone"]);
    // A postulate does not stand in for the broken member.
    let assumed = GROUP.replace("Q(n) by qp(k)", "Q(n) by pq(k)");
    let doc = run(&assumed.replace("spec allQ", "postulate spec allQ"));
    assert_eq!(doc["proofs"][0]["unfinished"], json!(["allQ"]), "{doc}");
    assert_eq!(proved(&doc), ["alone"]);
    // The names of its headings are not left behind.
    let doc = run(&GROUP.replace("P(n) by pq(k) }", "P(n) by qp(k) }"));
    let words: Vec<_> = answers(&doc).into_iter().map(|row| row.1).collect();
    assert_eq!(words[1..], ["waiting", "waiting", "checked"], "{doc}");
    // A first line that is wrong. The other member cannot be judged.
    let doc = run(&GROUP.replacen("proof allQ { decreases n", "proof allQ { decreases m", 1));
    let words: Vec<_> = answers(&doc).into_iter().map(|row| row.1).collect();
    assert_eq!(words, ["invalid", "invalid", "waiting", "checked"], "{doc}");
    let other = doc["proofs"][0]["error"]["message"].as_str().unwrap();
    assert!(
        other.contains("The first line of the proof of `allQ` is wrong"),
        "{other}"
    );
    assert_eq!(doc["error"], doc["proofs"][1]["error"]);
    assert_eq!(doc["proofs"][2]["unfinished"], json!(["allP", "allQ"]));
}

const TERMS: &str = "sort S function f(S) -> S function g(S, S) -> S
predicate P(S)
postulate spec e(x: S, y: S) { x = y or A }
postulate spec d(x: S, y: S) { x = y }
postulate spec p(x: S) { P(x) }
spec heavy(x0: S, x1: S, x2: S, x3: S, x4: S) { A or not A }
";

fn term(next: &mut impl FnMut(usize) -> usize, depth: usize) -> String {
    match next(if depth == 0 { 1 } else { 4 }) {
        0 => format!("x{}", next(5)),
        1 => format!("f({})", term(next, depth - 1)),
        _ => format!("g({}, {})", term(next, depth - 1), term(next, depth - 1)),
    }
}

/// Many equations in blocks inside each other. Each further block asks about
/// all of them again.
fn heavy() -> String {
    let mut seed = 1_u64;
    let mut next = |n: usize| {
        seed = seed.wrapping_mul(0x5851_F42D_4C95_7F2D).wrapping_add(11);
        (seed >> 33) as usize % n
    };
    let mut s = String::from("proof heavy {\n");
    for level in 0..9 {
        for at in 0..24 {
            if at < 2 && matches!(2 * level + at, 2..6) {
                let x = 2 * level + at - 2;
                s += &format!("x{x} = x{0} by d(x{x}, x{0})\n", x + 1);
            } else if next(2) == 0 {
                let x = term(&mut next, 2);
                s += &format!("P({x}) by p({x})\n");
            } else {
                let (x, y) = (term(&mut next, 2), term(&mut next, 2));
                s += &format!("{x} = {y} or A by e({x}, {y})\n");
            }
        }
        s += &format!("if {} = {} {{\n", term(&mut next, 2), term(&mut next, 2));
    }
    s + &"if A { }\n".repeat(200) + &"}\n".repeat(9) + "done }\n"
}

#[test]
fn a_heavy_proof_leaves_the_others_their_work() {
    let heavy = heavy();
    let head = HEAD
        .replace("spec two { A }", "")
        .replace("spec four { A }", "");
    let src = format!(
        "{head}{TERMS}{}{heavy}{}",
        proof("one", "a"),
        proof("three", "a")
    );
    let doc = run(&src);
    let said = doc["error"]["message"].as_str().unwrap_or("none");
    assert!(said.starts_with("This proof is too much work"), "{said}");
    let all = [
        ("one", "checked"),
        ("heavy", "unsupported"),
        ("three", "checked"),
    ];
    assert_eq!(answers(&doc), all);
}

#[test]
fn a_declaration_or_an_open_brace_stops_the_walk() {
    let (one, three) = (proof("one", "a"), proof("three", "a"));
    // A wrong declaration: what stands above it keeps its answer.
    let doc = run(&format!("{HEAD}{one}spec five {{ C }}\n{three}"));
    assert_eq!(answers(&doc), [("one", "checked")]);
    assert_eq!(doc["stopped"], doc["error"]);
    // It does not hide an earlier mistake.
    let doc = run(&format!(
        "{HEAD}{}spec five {{ C }}\n{three}",
        proof("one", "B")
    ));
    assert_eq!(doc["error"], doc["proofs"][0]["error"]);
    assert_ne!(doc["stopped"], doc["error"]);
    assert_eq!(doc["proofs"].as_array().unwrap().len(), 1);
    // Braces that do not match.
    for bad in [
        "proof two { A by B\n",
        "proof two { cases { A { A by B\ndone }\n",
        "proof two\n",
    ] {
        let src = format!("{HEAD}{one}{bad}{three}");
        let doc = run(&src);
        assert_eq!(answers(&doc).len(), 2, "{src}");
        let at = doc["stopped"]["span"]["start"].as_u64().unwrap() as usize;
        assert!(src[at..].starts_with("proof three"), "{doc}");
    }
    let doc = run(&format!(
        "{HEAD}{one}proof two {{ A by B\ndone }} }}\n{three}"
    ));
    assert!(!doc["stopped"].is_null());
    // Wrong names stop only their proof.
    for bad in [
        "proof nobody { A by a\ndone }\n",
        "proof two x { A by a\ndone }\n",
    ] {
        let doc = run(&format!("{HEAD}{one}{bad}{three}"));
        assert_eq!(answers(&doc)[2], ("three", "checked"), "{doc}");
        let end = doc["proofs"][1]["span"]["end"].as_u64().unwrap();
        assert_eq!(end as usize, HEAD.len() + one.len() + bad.len() - 1);
        assert!(doc["stopped"].is_null());
    }
}

#[test]
fn a_citation_that_turns_out_wrong_is_the_mistake_of_its_proof() {
    let src = format!(
        "data N {{ Z }}\n{HEAD}postulate two\n{}{}",
        proof("one", "two"),
        proof("two", "one")
    );
    let doc = run(&src);
    if let Some(at) = doc["error"]["span"]["start"].as_u64() {
        let mut rows = doc["proofs"].as_array().unwrap().iter();
        let at_fault = rows.find(|row| {
            let span = &row["span"];
            (span["start"].as_u64().unwrap()..span["end"].as_u64().unwrap()).contains(&at)
        });
        assert_eq!(at_fault.unwrap()["error"], doc["error"]);
        assert_eq!(at_fault.unwrap()["checked"], false);
    }
    assert_ne!(doc["checked"], true, "{doc}");
}

/// The finder still works at the first mistake.
#[test]
fn the_finder_sees_the_first_open_proof() {
    let src = format!(
        "{HEAD}{}proof two {{ done }}\n{}",
        proof("one", "a"),
        proof("three", "a")
    );
    let (doc, prefix) = inspection::inspect(&src);
    assert_eq!(doc["can_suggest"], true);
    let prefix = prefix.unwrap();
    assert_eq!(prefix.target.name, "two");
    assert_eq!(doc["proofs"][2]["checked"], true);
    // Not `three`: it is proved further down.
    assert!(prefix.not_offered.contains(&"one"));
    assert!(!prefix.not_offered.contains(&"three"));
}

// Which proofs lean on each other is a question about the good ones. A bad
// one beside them hides nothing, wherever it stands.
#[test]
fn a_failed_proof_hides_no_circle() {
    let circle = [proof("two", "a"), proof("one", "two"), proof("two", "one")];
    let bad = ["proof one { done }\n".to_owned(), proof("one", "B")];
    for data in ["", "data N { Z }\n"] {
        for bad in &bad {
            for at in 0..=3 {
                let mut all = circle.to_vec();
                all.insert(at, bad.clone());
                let doc = run(&format!("{data}{HEAD}{}", all.concat()));
                let mut words = answers(&doc);
                words.remove(at);
                let word = |at: usize| words[at].1;
                assert_eq!([word(0), word(1)], ["checked", "checked"], "{at} {doc}");
                assert_eq!(word(2), "invalid", "{at} {doc}");
                assert_eq!(proved(&doc), ["two", "one"]);
            }
        }
    }
    // A good one beside them that does not lean back makes it no circle.
    let mut all = circle.to_vec();
    all.push(proof("one", "a"));
    let doc = run(&format!("{HEAD}{}", all.concat()));
    assert!(answers(&doc).iter().all(|row| row.1 == "checked"), "{doc}");
}

// `three` stands by `two`. Its other proof does not, but waits. So what
// proves `two` by `three` waits as well.
#[test]
fn a_proof_waits_for_what_stands_only_by_its_own_statement() {
    let all = [
        proof("one", "B"),
        proof("two", "a"),
        proof("three", "two"),
        proof("three", "one"),
        proof("two", "three"),
    ];
    let doc = run(&format!("{HEAD}{}", all.concat()));
    let words = answers(&doc);
    assert_eq!(words[1..3], [("two", "checked"), ("three", "checked")]);
    assert_eq!(words[3..], [("three", "waiting"), ("two", "waiting")]);
    assert_eq!(doc["proofs"][4]["waits"], json!(["three"]));
    assert_eq!(doc["proofs"][4]["unfinished"], json!(["one"]));
}

// A brace that is missing hides neither the proofs below it nor that the
// reading stopped. Who cites something there is not to blame.
#[test]
fn nothing_vanishes_below_a_missing_brace() {
    let (user, last) = (proof("one", "two"), proof("two", "a"));
    let doc = |middle: &str, last: &str| run(&format!("{HEAD}{user}{middle}{last}"));
    // Without the first brace the end of the proof is still clear.
    let headless = "proof three\nA by a\ndone }\n";
    let reply = doc(headless, &last);
    let all = [("one", "checked"), ("three", "invalid"), ("two", "checked")];
    assert_eq!(answers(&reply), all);
    assert!(reply["stopped"].is_null());
    let reply = doc(headless, "postulate two\n");
    assert_eq!(answers(&reply), all[..2]);
    assert_eq!(reply["postulates"], json!(["a", "two"]));
    // Without the last one it is not, so the rest is not judged.
    let reply = doc("proof three { A by a\ndone\n", &last);
    let all = [("one", "waiting"), ("three", "invalid")];
    assert_eq!(answers(&reply), all);
    assert_eq!(reply["proofs"][0]["waits"], json!(["two"]));
    assert!(!reply["stopped"].is_null());
    // Nor is what comes after a line that begins nothing.
    let reply = doc("proof three { A by a\ndone } }\n", &last);
    let all = [("one", "waiting"), ("three", "checked")];
    assert_eq!(answers(&reply), all);
    assert!(!reply["stopped"].is_null());
    let reply = doc("} spec five { A }", &proof("three", "five"));
    assert_eq!(answers(&reply), all[..1]);
    let late = "} spec five { A } postulate five";
    let reply = run(&format!("{HEAD}{user}{}{late}", proof("four", "five")));
    let message = reply["proofs"][1]["error"]["message"].as_str().unwrap();
    assert!(message.contains("could not be read"), "{message}");
}

// Each proof of a circle says who uses whom, a long circle in short.
#[test]
fn the_reply_about_a_long_circle_stays_short() {
    let mut source = String::from("predicate A\n");
    for at in 0..300 {
        source += &format!("spec t{at} {{ A }}\n");
    }
    for at in 0..300 {
        source += &proof(&format!("t{at}"), &format!("t{}", (at + 1) % 300));
    }
    let reply = check_source(&source, source.len());
    assert!(reply.len() < 20 * source.len(), "{}", reply.len());
    let doc: Value = serde_json::from_str(&reply).unwrap();
    let message = doc["error"]["message"].as_str().unwrap();
    assert!(message.contains(", 295 more, t299 uses t0"), "{message}");
}

#[test]
fn a_file_may_begin_with_words_that_cannot_be_read() {
    for src in [
        "dat N { Z }\ndata L { Nil }",
        "x\nspec a { P }\nproof a { P by b\ndone }\nspec b { P }",
    ] {
        let doc = run(src);
        let message = doc["error"]["message"].as_str().unwrap();
        assert!(message.starts_with("Expected a declaration"), "{doc}");
        assert_eq!(doc["error"]["span"]["start"], 0);
    }
}

// The brace is the mistake, not what stands below it.
#[test]
fn a_definition_is_no_part_of_an_open_proof() {
    let head = "data M { X, Y } predicate P postulate spec p { P } spec a { P }\n";
    for next in ["def f(m: M) -> M { f(m) = Y }", "data K { L }"] {
        let src = format!("{head}proof a {{ P by p\ndone\n{next} spec b {{ P }}");
        let doc = run(&src);
        let at = doc["error"]["span"]["start"].as_u64().unwrap() as usize;
        assert!(src[at..].starts_with(next), "{doc}");
        assert_eq!(doc["stopped"]["span"], doc["error"]["span"]);
        assert_eq!(answers(&doc), [("a", "invalid")]);
    }
}

// Nobody can say yet that a name is wrong if it may be declared where the
// file could not be read. That place is the mistake.
#[test]
fn what_may_be_declared_in_unread_text_is_waited_for() {
    let head = "predicate P postulate spec p { P } spec a { P } spec b { P }\n";
    let below = "oops\npostulate spec q { P }";
    let src = format!("{head}proof a {{ P by q\ndone }}\nproof b {{ P by p\ndone }}\n{below}");
    let doc = run(&src);
    let at = doc["error"]["span"]["start"].as_u64().unwrap() as usize;
    assert!(src[at..].starts_with("oops"), "{doc}");
    assert_eq!(answers(&doc), [("a", "open"), ("b", "checked")]);
    let said = doc["proofs"][0]["error"]["message"].as_str().unwrap();
    assert!(
        said.starts_with("`q` may be declared further down"),
        "{said}"
    );
    // A mistake of its own is still one, and so is a name that is nowhere.
    for wrong in ["P by a", "P by nowhere"] {
        let src = format!("{head}proof a {{ {wrong}\ndone }}\nproof b {{ P by q\ndone }}\n{below}");
        let doc = run(&src);
        assert_eq!(doc["error"], doc["proofs"][0]["error"], "{doc}");
        assert_eq!(doc["status"], "invalid", "{doc}");
    }
    // A declaration above it can lack something too.
    let src = format!("data N {{ Z }}\nspec c {{ R(Z) }}\n{below}\npredicate R(N)");
    let at = run(&src)["error"]["span"]["start"].as_u64().unwrap() as usize;
    assert!(src[at..].starts_with("oops"));
}

#[test]
fn a_missing_brace_above_a_type_is_the_mistake() {
    for head in [
        "predicate P(N)",
        "postulate spec p(n: N) { P(n) }\npredicate P(N)",
    ] {
        let doc = run(&format!("{head}\nspec q(n: N) {{ P(n)\ndata N {{ Z }}"));
        assert_eq!(doc["error"]["message"], "Expected `}`", "{head}");
        let at = doc["error"]["span"]["start"].as_u64().unwrap() as usize;
        assert_eq!(at, head.len() + "\nspec q(n: N) { P(n)\n".len());
    }
}

// The list of `allow` ends with its line, also if a statement in it has a name
// that begins a declaration elsewhere.
#[test]
fn a_rule_called_def_or_data_can_be_allowed() {
    for name in ["def", "data"] {
        for list in [name.to_owned(), format!("p, {name}"), format!("{name}, p")] {
            let source = format!(
                "sort T predicate P(T) predicate B(T)
postulate spec p(x: T) {{ B(x) implies P(x) }}
postulate spec {name}(x: T) {{ B(x) }}
spec goal(x: T) {{ P(x) }}
proof goal {{
    allow {list}
    B(x) by {name}(x)
    P(x) by p(x)
    done
}}
spec next(x: T) {{ B(x) }}
proof next {{
    allow {list}
    cases {{ P(x) {{ B(x) by {name}(x) }} else {{ B(x) by {name}(x) }} }}
    done
}}"
            );
            let doc: Value = serde_json::from_str(&check_source(&source, 0)).unwrap();
            assert_eq!(doc["checked"], true, "{list}: {}", doc["error"]);
        }
    }
}
