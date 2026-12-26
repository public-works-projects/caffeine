#![forbid(unsafe_code)]
//! A finished block lifts what all its branches have, if they cover
//! everything. A case holds exactly its heading.
use caffeine_view::{check_source, record_source};
use serde_json::{Value, json};

const NAMES: &str = "predicate A predicate B predicate C predicate F\n\
    postulate spec ab { A or B }\npostulate spec bc { B or C }\n\
    postulate spec ca { C or A }\npostulate spec abc { A or B or C }\n\
    postulate spec af { A implies F }\npostulate spec bf { B implies F }\n\
    postulate spec cf { C implies F }\npostulate spec ba { B implies A }\n\
    postulate spec bnf { (not A and B) implies F }\n\
    postulate spec nnf { (not A and not B) implies F }\n\
    postulate spec abf { (A and B) implies F }\n\
    postulate spec bcf { (B and C) implies F }\n\
    postulate spec caf { (C and A) implies F }\n\
    postulate spec dead { B implies not A }\n\
    predicate G predicate X\npostulate spec ag { A implies G }\n\
    postulate spec bg { B implies G }\npostulate spec f { F }\n\
    postulate spec no { A implies not A }\npostulate spec nob { B implies not B }\n\
    postulate spec xaf { A implies (X implies F) }\n\
    postulate spec xbf { B implies (X implies F) }\n";

fn source(proof: &str) -> String {
    source_for("F or not F", proof)
}

fn source_for(goal: &str, proof: &str) -> String {
    format!("{NAMES}spec t {{ {goal} }}\nproof t {{\n{proof}\ndone\n}}\n")
}

fn reply(proof: &str) -> Value {
    let src = source(proof);
    let at = src.rfind("done").unwrap();
    serde_json::from_str(&check_source(&src, at)).unwrap()
}

fn checks(proof: &str) -> Value {
    let doc = reply(proof);
    assert_eq!(doc["checked"], true, "{proof}\n{}", doc["error"]);
    assert!(record_source(&source(proof)).is_ok(), "{proof}");
    doc
}

fn refused(proof: &str) -> String {
    let doc = reply(proof);
    assert_eq!(doc["checked"], false, "{proof}");
    doc["error"]["message"].as_str().unwrap().to_owned()
}

fn rows(doc: &Value) -> &[Value] {
    doc["scope"]["tree"]["facts"].as_array().unwrap()
}

// What each block lifted, and its note. Blocks come in the order they begin.
fn blocks(doc: &Value) -> Vec<(Vec<&str>, Option<&str>)> {
    let blocks = doc["scope"]["tree"]["blocks"].as_array().unwrap().iter();
    let blocks = blocks.map(|block| {
        let ids = block["lifted"].as_array().unwrap().iter();
        let row = |id: &Value| &rows(doc)[id.as_u64().unwrap() as usize];
        let ids = ids.map(|id| row(id)["formula"].as_str().unwrap());
        (ids.collect(), block["note"]["message"].as_str())
    });
    blocks.collect()
}

fn lifts(proof: &str, wanted: &[&str]) {
    let doc = checks(proof);
    let (lifted, note) = &blocks(&doc)[0];
    assert_eq!((lifted.as_slice(), *note), (wanted, None), "{proof}");
}

#[test]
fn every_shared_fact_is_lifted_once() {
    let known = "A or B by ab\n";
    for (block, wanted) in [
        ("cases { A { F by af } B { F by bf } }", vec!["F"]),
        (
            "cases { A { F by af\nG by ag } B { G by bg\nF by bf } }",
            vec!["F", "G"],
        ),
        // The heading counts, and so does what it opens.
        ("cases { A { } B { A by ba } }", vec!["A"]),
        (
            "A implies F by af\ncases { A { } B { F by bf } }",
            vec!["F"],
        ),
        // A whole `and` brings its parts along.
        (
            "cases { A { F by af\nG by ag\nF and G by F } B { F by bf\nG by bg\nG and F by F } }",
            vec!["F", "G", "F and G"],
        ),
        ("cases { A { F by af } B { G by bg } }", vec![]),
        ("cases { A { F by af } B { } }", vec![]),
        // One branch has nothing to agree with.
        ("if A { F by af }", vec![]),
        ("if A { F by af } else { B by ab\nF by bf }", vec!["F"]),
        (
            "cases { A { F by af } else { B by ab\nF by bf } }",
            vec!["F"],
        ),
    ] {
        lifts(&format!("{known}{block}"), &wanted);
    }
    checks(&format!(
        "{known}cases {{ A {{ F by af }} B {{ F by bf }} }}\nG or F by F"
    ));
}

#[test]
fn a_false_branch_agrees_with_everything() {
    let known = "A or B by ab\n";
    let (a, b) = ("not A by no\nfalse by A", "not B by nob\nfalse by B");
    let one = format!("{known}cases {{ A {{ {a} }} B {{ F by bf }} }}");
    lifts(&one, &["B", "F"]);
    let all = format!("{known}cases {{ A {{ {a} }} B {{ {b} }} }}");
    lifts(&all, &["false"]);
    // A contradiction that no line states is not `false`.
    let unsaid = format!("{known}cases {{ A {{ not A by no }} B {{ F by bf }} }}");
    lifts(&unsaid, &[]);
}

#[test]
fn nested_blocks_lift_inside_out() {
    let proof = "cases {\n\
        A { B or C by bc\ncases { B { F by abf } C { F by caf } } }\n\
        else { B by ab\nC by ca\nF by bcf }\n}";
    let doc = checks(proof);
    assert_eq!(blocks(&doc), [(vec!["F"], None), (vec!["F"], None)]);
    let places: Vec<_> = rows(&doc)
        .iter()
        .filter(|row| row["reading"] == "lifted")
        .map(|row| row["scope"].as_u64().unwrap())
        .collect();
    assert_eq!(places, [1, 0]);
}

#[test]
fn a_block_that_leaves_a_gap_lifts_nothing_and_says_so() {
    let three = "A or B by ab\nB or C by bc\nC or A by ca\n";
    let pairs = "A and B { F by abf } B and C { F by bcf }";
    let open = format!("{three}cases {{ {pairs} }}");
    let doc = checks(&open);
    let note = "Nothing is lifted. Missing: not B";
    assert_eq!(blocks(&doc), [(vec![], Some(note))]);
    // The implications stay.
    checks(&format!(
        "{open}\n(A and B) implies F by (A and B) implies F"
    ));
    let told = refused(&format!("{open}\nG or F by F"));
    assert_eq!(told, "Still need F before using it");
    lifts(
        &format!("{three}cases {{ {pairs} C and A {{ F by caf }} }}"),
        &["F"],
    );
    // The denial that `else` adds has to be covered too.
    let doc = checks("B or C by bc\ncases { B { F by bf } else A { F by af } }");
    let note = "Nothing is lifted. Missing: not B, not A";
    assert_eq!(blocks(&doc), [(vec![], Some(note))]);
    // It says so too if the branches share nothing. An `if` without `else`
    // leaves its gap on purpose.
    let doc = checks("cases { A { F by af } C { F or C by C } }");
    let note = "Nothing is lifted. Missing: not A, not C";
    assert_eq!(blocks(&doc), [(vec![], Some(note))]);
    lifts("if A { F by af }", &[]);
}

#[test]
fn a_lifted_row_keeps_what_it_depends_on() {
    let block = "cases { A { X implies F by xaf\nF by X } B { X implies F by xbf\nF by X } }";
    let source = source_for("X implies F", &format!("A or B by ab\nassume X\n{block}"));
    let at = source.rfind("done").unwrap();
    let doc: Value = serde_json::from_str(&check_source(&source, at)).unwrap();
    assert_eq!(doc["checked"], true, "{}", doc["error"]);
    let lifted = |formula: &str| {
        let mut rows = rows(&doc).iter();
        let row = rows.find(|row| row["reading"] == "lifted" && row["formula"] == formula);
        row.unwrap().clone()
    };
    // The implication needs no X and goes all the way out. It opens to F
    // under X, so the block does not repeat F there.
    let x = lifted("X implies F");
    assert_eq!((&x["scope"], &x["support"]), (&json!(0), &json!([])));
    let f = rows(&doc).last().unwrap();
    assert_eq!((&f["formula"], &f["scope"]), (&json!("F"), &json!(1)));
    assert_eq!(f["support"], json!([1]));
    // Without it F itself is lifted, and stays under X.
    let direct = source
        .replace("X implies F by xaf\n", "")
        .replace("X implies F by xbf\n", "");
    let direct = direct
        .replacen("F by X", "F by xaf", 1)
        .replacen("F by X", "F by xbf", 1);
    let doc: Value =
        serde_json::from_str(&check_source(&direct, direct.rfind("done").unwrap())).unwrap();
    let f = rows(&doc).last().unwrap();
    assert_eq!(f["reading"], "lifted");
    assert_eq!((&f["scope"], &f["support"]), (&json!(1), &json!([1])));
    assert!(record_source(&source).is_ok());
    // A fact under an `assume` of the branch is not a fact of the branch.
    let inner = "A or B by ab\nX implies X or F by lem(X)\n\
        cases { A { X implies F by xaf\nassume X\nF by X } B { F by bf } }";
    lifts(inner, &[]);
}

#[test]
fn what_one_branch_lacks_stays_inside() {
    let known = "A or B by ab\n";
    for (block, claim) in [
        ("cases { A { F by af } B { G by bg } }", "F"),
        ("cases { A { G by ag } B { } }", "G"),
        ("if A { G by ag }", "G"),
        ("if A { G by ag } else { }", "G"),
        ("cases { A { G by ag } A { G by ag } }", "G"),
        ("cases { A { G by ag } else C { G or C by C } }", "G"),
    ] {
        let doc = checks(&format!("{known}{block}"));
        assert!(blocks(&doc)[0].0.is_empty(), "{block}");
        assert!(
            !rows(&doc)
                .iter()
                .any(|row| row["scope"] == 0 && row["formula"] == claim),
            "{block}"
        );
        refused(&format!("{known}{block}\n{claim} or X by {claim}"));
    }
}

#[test]
fn a_case_holds_exactly_its_heading() {
    let told = refused("A or B by ab\ncases { B { F by bnf } A { F by af } }");
    assert_eq!(told, "bnf needs not A");
    lifts(
        "A or B by ab\ncases { A { F by af } else B { F by bnf } }",
        &["F"],
    );
    // A finished branch can be used in a later one.
    lifts(
        "A or B by ab\ncases { A { F by af } B { A by ba\nF by A } }",
        &["A", "F"],
    );
}

#[test]
fn a_block_is_not_written_as_a_reason() {
    for (block, word) in [
        ("cases { A { F by af } B { F by bf } }", "cases"),
        ("if A { F by af } else { F by f }", "if"),
    ] {
        assert_eq!(
            refused(&format!("A or B by ab\nF by {block}")),
            format!(
                "Write the block alone, `{word} ..` without `F by`. \
                 What every branch shows is lifted out of it"
            )
        );
    }
    let told = refused("A or B by ab\ncases { A { B { F by bf } } }");
    assert!(told.starts_with("A case belongs in"), "{told}");
    let told = refused("A or B by ab\ncases { A { F by af } F by af }");
    assert!(told.starts_with("Only a case can stand here"), "{told}");
}

#[test]
fn the_reply_shows_the_branches_as_the_evidence() {
    let block = "cases { A { F by af } else B { A by ba\nF by A } }";
    let proof = format!("A or B by ab\n{block}");
    let (doc, src) = (checks(&proof), source(&proof));
    let row = rows(&doc).last().unwrap();
    let [start, end] = ["start", "end"].map(|k| row["span"][k].as_u64().unwrap() as usize);
    assert_eq!(&src[start..end], block);
    assert_eq!(row["reading"], "lifted");
    assert_eq!(row["scope"], 0);
    assert_eq!(row["notices"], json!([]));
    let lifted = &doc["scope"]["tree"]["blocks"][0]["lifted"];
    assert_eq!(lifted.as_array().unwrap().last(), Some(&row["id"]));
    let branches = row["branches"].as_array().unwrap();
    let headings: Vec<_> = branches.iter().map(|b| &b["heading"]).collect();
    assert_eq!(headings, ["A", "else B"]);
    for branch in branches {
        let first = branch["rows"][0].as_u64().unwrap() as usize;
        assert_eq!(rows(&doc)[first]["formula"], "F");
        assert_eq!(rows(&doc)[first]["scope"], branch["scope"]);
    }
}

#[test]
fn a_block_that_only_repeats_is_idle() {
    let idle = "Every branch only repeats what was known before the block.";
    let doc = checks("F by f\nif A { F by f } else { F by f }");
    assert_eq!(blocks(&doc), [(vec![], Some(idle))]);
    assert_eq!(
        doc["scope"]["tree"]["blocks"][0]["note"]["severity"],
        "warning"
    );
    lifts("F by f\nif A { F by f } else { }", &[]);
    lifts(
        "A or B by ab\nF by f\ncases { A { F by f\nG by ag } B { G by bg } }",
        &["G"],
    );
}

#[test]
fn a_cover_that_needs_a_question_says_which() {
    // Neither case is about C or D, but only they show that one must hold.
    let said = [
        ("w", "A or C or D"),
        ("x", "A or C or not D"),
        ("y", "B or not C or D"),
        ("z", "B or not C or not D"),
    ];
    let rules = said.map(|(name, says)| format!("postulate spec {name} {{ {says} }}\n"));
    let known = said.map(|(name, says)| format!("{says} by {name}\n"));
    let ask = |first: &str| {
        let cases = "cases { A { F by af } B { F by bf } }";
        let proof = format!("{}{first}\n{cases}", known.concat());
        let new = format!("predicate D\n{}spec t", rules.concat());
        let src = source(&proof).replacen("spec t", &new, 1);
        let at = src.rfind("done").unwrap();
        serde_json::from_str::<Value>(&check_source(&src, at)).unwrap()
    };
    let doc = ask("");
    let note = blocks(&doc)[0].1.unwrap();
    let hint = "forcing does not show it without cases on C.";
    assert!(note.ends_with(hint), "{note}");
    let doc = ask("if C { A or B by C } else { A or B by not C }");
    assert_eq!(blocks(&doc), [(vec!["A or B"], None), (vec!["F"], None)]);
}

#[test]
fn a_parcel_that_always_arrives_makes_us_happy() {
    let source = "predicate Snow predicate Rain predicate Arrives predicate Happy\n\
        postulate spec sky { Snow or Rain }\n\
        postulate spec sled { Snow implies Arrives }\n\
        postulate spec van { Rain implies Arrives }\n\
        postulate spec glad { Arrives implies Happy }\n\
        spec t { Happy }\nproof t {\n\
        Snow or Rain by sky\nArrives implies Happy by glad\n\
        cases { Snow { Arrives by sled } Rain { Arrives by van } }\n\
        Happy by Arrives\ndone\n}";
    let doc: Value = serde_json::from_str(&check_source(source, source.len())).unwrap();
    assert_eq!(doc["checked"], true, "{}", doc["error"]);
}

#[test]
fn spelling_does_not_decide_what_is_shared() {
    let known = "A or B by ab\n";
    // `not B` and then `else` is B, so it opens `B implies F` as B does.
    let turned = "if not B { A by ab\nF by af } else { }";
    lifts(&format!("B implies F by bf\n{known}{turned}"), &["F"]);
    let contra = "not F implies not A by af\ncases { A { } B { F by bf } }";
    lifts(&format!("{known}{contra}"), &["F"]);
    let equal = "sort S predicate A predicate B\npostulate spec ab { A or B }\n\
        postulate spec p(x: S, y: S) { A implies x = y }\n\
        postulate spec q(x: S, y: S) { B implies y = x }\n\
        spec t(a: S, b: S) { a = b }\nproof t {\nA or B by ab\n\
        cases { A { a = b by p(a, b) } B { b = a by q(a, b) } }\ndone\n}\n";
    let doc: Value = serde_json::from_str(&check_source(equal, equal.len())).unwrap();
    assert_eq!(doc["checked"], true, "{}", doc["error"]);
    assert!(record_source(equal).is_ok());
}

#[test]
fn one_branch_that_covers_everything_lifts() {
    let inner = "cases { A { F by af } B { F by bf } }";
    let doc = checks(&format!(
        "A or B by ab\ncases {{ A or B {{ {inner} }} }}\nF or G by F"
    ));
    assert_eq!(blocks(&doc), [(vec!["F"], None), (vec!["F"], None)]);
}

#[test]
fn an_implication_that_both_branches_show_is_shared() {
    let known = "A or B by ab\n";
    let both = "cases { A { if X { F by af } } B { if X { F by bf } } }";
    lifts(&format!("{known}{both}"), &["X implies F"]);
    let one = "cases { A { if X { F by af } } B { if G { F by bf } } }";
    lifts(&format!("{known}{one}"), &[]);
}

#[test]
fn unrestrict_accepts_what_a_block_lifted() {
    let known = "A or B by ab\ncases { A { F by af } B { F by bf } }\n";
    for inner in ["F by f\nunrestrict F", "unrestrict F"] {
        let doc = checks(&format!("{known}cases {{ B {{ {inner} }} else {{ }} }}"));
        let row = rows(&doc).iter().find(|row| row["reading"] == "unrestrict");
        assert_eq!(row.unwrap()["notices"][0]["code"], "already_in_scope");
    }
    refused("A or B by ab\ncases { B { unrestrict F\nF by bf } }");
}

#[test]
fn many_shared_facts_and_many_blocks_all_lift() {
    let names: Vec<_> = (0..100).map(|n| format!("P{n}")).collect();
    let declare = |n: &String| {
        format!(
            "predicate {n}\npostulate spec a{n} {{ A implies {n} }}\npostulate spec b{n} {{ B implies {n} }}\n"
        )
    };
    let rules: String = names.iter().map(declare).collect();
    let lines = |side: &str| -> String {
        names
            .iter()
            .map(|n| format!("{n} by {side}{n}\n"))
            .collect()
    };
    let wide = format!("cases {{ A {{ {} }} B {{ {} }} }}", lines("a"), lines("b"));
    let long = names[..50].iter();
    let long = long.map(|n| format!("cases {{ A {{ {n} by a{n} }} B {{ {n} by b{n} }} }}\n"));
    for (proof, wanted) in [(wide, 100), (long.collect(), 50)] {
        let source = format!(
            "predicate A predicate B\npostulate spec ab {{ A or B }}\n{rules}\
             spec t {{ P49 }}\nproof t {{\nA or B by ab\n{proof}\ndone\n}}\n"
        );
        let at = source.rfind("done").unwrap();
        let doc: Value = serde_json::from_str(&check_source(&source, at)).unwrap();
        assert_eq!(doc["checked"], true, "{}", doc["error"]);
        let lifted = rows(&doc).iter().filter(|row| row["reading"] == "lifted");
        assert_eq!(lifted.count(), wanted);
    }
}

#[test]
fn a_note_names_only_the_gap() {
    // The other rows have nothing to do with it.
    let doc = checks("A or B by ab\ncases { X { G or not G by lem(G) } X and F { } }");
    let note = "Nothing is lifted. Missing: not X";
    assert_eq!(blocks(&doc), [(vec![], Some(note))]);
}

#[test]
fn a_plain_arrow_is_turned_by_a_line() {
    let shared = |known: &str, line: &str, goal: &str| {
        let source = format!(
            "predicate P predicate Q predicate R\npostulate spec rp {{ {known} }}\n\
             postulate spec qr {{ Q implies {goal} }}\npostulate spec qp {{ Q or not P }}\n\
             spec t {{ {goal} }}\nproof t {{\nQ or not P by qp\n{known} by rp\n\
             cases {{ Q {{ {goal} by qr }} not P {{ {line} }} }}\ndone\n}}\n"
        );
        let at = source.rfind("done").unwrap();
        let doc: Value = serde_json::from_str(&check_source(&source, at)).unwrap();
        assert_eq!(doc["checked"], true, "{line}\n{}", doc["error"]);
        let lifted: Vec<_> = blocks(&doc)[0].0.iter().map(ToString::to_string).collect();
        assert_eq!(
            lifted,
            if line.is_empty() {
                vec![]
            } else {
                vec![goal.to_owned()]
            }
        );
    };
    for line in [
        "",
        "not R by not P",
        "not R by not P implies not R",
        "not R by R implies P",
    ] {
        shared("R implies P", line, "not R");
    }
    for line in ["", "R by not P", "R by not P implies R", "R by P or R"] {
        shared("P or R", line, "R");
    }
    for line in ["", "R by not P", "R by not P implies R"] {
        shared("not not P or R", line, "R");
    }
}

#[test]
fn a_block_opens_as_the_row_it_shows() {
    let file = |known: &str, line: &str| {
        let source = format!(
            "predicate A predicate B predicate C predicate G\n\
             postulate spec e {{ B implies G }}\npostulate spec nb {{ not B implies A }}\n\
             spec t {{ not A implies G }}\nproof t {{\nB implies G by e\n{known}\n\
             if not A {{ {line} }}\ndone\n}}\n"
        );
        let doc: Value = serde_json::from_str(&check_source(&source, 0)).unwrap();
        doc["checked"] == true
    };
    for (line, checks) in [
        ("G by B", true),
        ("G or C by B or C", true),
        ("G by C", false),
    ] {
        for known in ["not B implies A by nb", "if B { } else { A by nb }"] {
            assert_eq!(file(known, line), checks, "{known}\n{line}");
        }
    }
}

// What the rows and their equations give anew is not paid for at each line.
#[test]
fn many_lines_after_many_equations() {
    let terms: Vec<_> = (0..=70).map(|i| format!("x{i}: S")).collect();
    let mut source = format!(
        "sort S predicate G predicate Q(S, S)\npostulate spec eo(x: S, y: S) {{ x = y or G }}\n\
         postulate spec q(x: S, y: S) {{ Q(x, y) }}\npostulate spec nq(x: S, y: S) {{ not Q(x, y) }}\n\
         spec t({}) {{ G or not G }}\nproof t {{\n",
        terms.join(", ")
    );
    for i in 1..=70 {
        let j = 70 - i;
        source += &format!(
            "Q(x{i}, x0) by q(x{i}, x0)\nnot Q(x0, x{i}) by nq(x0, x{i})\nx{i} = x{j} or G by eo(x{i}, x{j})\n"
        );
    }
    source += &"G or not G by lem(G)\n".repeat(40);
    source += "done\n}\n";
    let doc: Value = serde_json::from_str(&check_source(&source, 0)).unwrap();
    assert_eq!(doc["checked"], true, "{}", doc["error"]);
}

// The first branch fails in both of its own cases, whatever `Q` says. The
// second one is still open, under any name, though the judge may begin with
// the first.
#[test]
fn a_branch_that_fails_leaves_the_others_open() {
    for name in ["p0", "p", "A", "Yo", "a", "zz", "M", "Nz"] {
        let source = format!(
            "data B {{ Yes, Nay }} sort C function c0 -> C predicate Q(x: B) predicate R(x: C)
            spec s({name}: B) {{ ((Nay = {name} iff {name} = Yes) or Q({name})) implies not R(c0) }}
            proof s {{ done }}"
        );
        let doc: Value = serde_json::from_str(&check_source(&source, 0)).unwrap();
        assert_eq!(doc["checked"], false, "{name}");
        let message = doc["error"]["message"].as_str().unwrap();
        assert!(message.starts_with("Still need"), "{name}: {message}");
    }
}
