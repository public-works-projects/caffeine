#![forbid(unsafe_code)]

use caffeine_steps::check_source;
use serde_json::Value;

const ADA: &str = r#"predicate Ada
predicate Bo
postulate spec boSays { Bo iff (Ada iff Bo) }
postulate spec adaSays { Ada iff (not Ada or not Bo) }
spec island { Ada and not Bo }
proof island {
    Ada iff (not Ada or not Bo) by adaSays
    cases {
        Ada {}
        else {
            Ada by not (not Ada or not Bo)
        }
    }
    Ada by lem(Ada)
    not Bo by Ada
    close
}
"#;

const BARBER: &str = r#"sort Person
predicate Shaves(Person, Person)
predicate Barber(Person)
postulate spec law(b: Person, x: Person) {
    Barber(b) implies (Shaves(b, x) iff not Shaves(x, x))
}
spec noBarber(b: Person) { not Barber(b) }
proof noBarber {
    Barber(b) implies (Shaves(b, b) iff not Shaves(b, b)) by law(b, b)
    if Barber(b) {
        false by Shaves(b, b) iff not Shaves(b, b)
    }
    not Barber(b) by Barber(b) implies false
    close
}
"#;

const ROUTE: &str = r#"predicate A
predicate B
predicate C
predicate F
postulate spec first { A implies F }
postulate spec second { (not A and B) implies F }
postulate spec fallback { (not A and not B) implies F }
spec route { F }
proof route {
    cases {
        A {
            F by first
        }
        else B {
            if C {
                F by second
            } else {
                F by second
            }
            F by lem(C)
        }
        else {
            F by fallback
        }
    }
    F by A or (not A and B) or (not A and not B)
    close
}
"#;

fn inspect(source: &str, offset: usize) -> Value {
    serde_json::from_str(&check_source(source, offset)).unwrap()
}

fn before_close(source: &str) -> Value {
    inspect(source, source.rfind("close").unwrap())
}

fn expect(source: &str, status: &str) -> Value {
    let reply = before_close(source);
    assert_eq!(reply["status"], status, "{source}\n{reply}");
    reply
}

fn reject(source: &str) -> Value {
    let reply = before_close(source);
    assert_eq!(reply["checked"], false, "{source}\n{reply}");
    reply
}

fn facts(reply: &Value) -> &[Value] {
    reply["scope"]["tree"]["facts"].as_array().unwrap()
}

fn root_fact(reply: &Value, formula: &str) -> bool {
    let root = &reply["scope"]["tree"]["root"];
    facts(reply)
        .iter()
        .any(|row| row["formula"] == formula && row["scope"] == *root)
}

#[test]
fn ada_checks_with_cases_and_if_without_materializing_iff_directions() {
    let iff = "Ada iff not Ada or not Bo";
    let cases = expect(ADA, "checked");
    let iff_rows = facts(&cases)
        .iter()
        .filter(|row| row["formula"] == iff)
        .count();
    assert_eq!(iff_rows, 1, "{cases}");
    assert!(!root_fact(&cases, "Ada implies (not Ada or not Bo)"));
    assert!(!root_fact(&cases, "not Ada or not Bo implies Ada"));

    let if_source = ADA.replace(
        "    cases {\n        Ada {}\n        else {\n            Ada by not (not Ada or not Bo)\n        }\n    }",
        "    if Ada {} else {\n        Ada by not (not Ada or not Bo)\n    }",
    );
    assert_ne!(if_source, ADA);
    let if_proof = expect(&if_source, "checked");
    for (reply, source) in [(&cases, ADA), (&if_proof, &if_source)] {
        let start = source.find("proof island").unwrap();
        let end = source.trim_end().len();
        let span = &reply["specs"][0]["proof_span"];
        assert_eq!(*span, serde_json::json!({"start":start,"end":end}));
    }
    assert_eq!(
        cases["specs"][0]["postulates"],
        if_proof["specs"][0]["postulates"]
    );
    let scopes = if_proof["scope"]["tree"]["scopes"].as_array().unwrap();
    let parents = scopes
        .iter()
        .filter(|s| s["kind"] == "arm")
        .collect::<Vec<_>>();
    assert_eq!(parents.len(), 2);
    assert!(parents.iter().all(|arm| arm["form"] == "if"));
    assert!(
        parents
            .iter()
            .all(|arm| arm["parent"] == if_proof["scope"]["tree"]["root"])
    );
    assert!(parents[0]["block_id"].is_number());
    assert_eq!(parents[0]["block_id"], parents[1]["block_id"]);
}

#[test]
fn the_barber_can_discharge_its_one_armed_refutation() {
    let reply = expect(BARBER, "checked");
    let tree = facts(&reply);
    let opened = tree
        .iter()
        .find(|row| row["formula"] == "Shaves(b, b) iff not Shaves(b, b)")
        .unwrap();
    assert_ne!(opened["scope"], reply["scope"]["tree"]["root"]);
    assert!(root_fact(&reply, "not Barber(b)"));
    assert!(!tree.iter().any(|row| {
        row["formula"] == "Shaves(b, b) implies not Shaves(b, b)"
            || row["formula"] == "not Shaves(b, b) implies Shaves(b, b)"
    }));
    let missing = BARBER.replace("    not Barber(b) by Barber(b) implies false\n", "");
    let r = expect(&missing, "checked");
    assert!(!root_fact(&r, "not Barber(b)"));
}

#[test]
fn ordered_guards_and_nested_covers_use_the_same_parent_context() {
    expect(ROUTE, "checked");
    let no_nested_cover = ROUTE.replace("            F by lem(C)\n", "");
    // Without the line the nested block lifts F to the same place.
    let derived = expect(&no_nested_cover, "checked");
    let here = |f: &&Value| f["formula"] == "F" && f["scope"] == 2;
    let lifted: Vec<_> = facts(&derived).iter().filter(here).collect();
    assert_eq!(lifted.len(), 1);
    assert_eq!(lifted[0]["reading"], "lifted");
    let omitted_parent_export =
        ROUTE.replace("    F by A or (not A and B) or (not A and not B)\n", "");
    let reply = expect(&omitted_parent_export, "checked");
    // The outer block lifts F, so the line that joins it is not needed.
    let last = facts(&reply).last().unwrap();
    assert_eq!(last["reading"], "lifted");
    assert!(root_fact(&reply, "F"));
    let wrong_ordered_paths = ROUTE.replace(
        "F by A or (not A and B) or (not A and not B)",
        "F by A or B or (not A and not B)",
    );
    let reply = expect(&wrong_ordered_paths, "checked");
    let step = facts(&reply).last().unwrap();
    assert_eq!(step["reading"], "wide");
    let inputs = step["conditional_inputs"].as_array().unwrap();
    assert!(
        inputs
            .iter()
            .any(|f| f["formula"] == "not A and B implies F")
    );
    assert!(!inputs.iter().any(|f| f["formula"] == "B implies F"));
    expect(&wrong_ordered_paths.replace("F by fallback", ""), "open");
}

#[test]
fn an_earlier_failed_test_is_available_on_its_own_in_each_later_arm() {
    let src = r#"predicate A
predicate B
predicate R
postulate spec relate { A iff R }
spec t { R or not R }
proof t {
    A iff R by relate
    cases {
        A {}
        else B {
            not R by not A
        }
        else {
            not R by not A
        }
    }
    R or not R by lem(R)
    close
}
"#;
    let reply = expect(src, "checked");
    let opened_negative = facts(&reply)
        .iter()
        .filter(|row| row["formula"] == "not R" && !row["reason_span"].is_object())
        .count();
    assert_eq!(opened_negative, 2, "{reply}");
    assert!(!root_fact(&reply, "not R"));
}

#[test]
fn an_earlier_conditional_can_reopen_in_a_later_compatible_arm() {
    let src = r#"predicate A
predicate F
postulate spec yes { A implies F }
postulate spec no { not A implies F }
spec t { F }
proof t {
    if A { F by yes } else {}
    if A {} else { F by no }
    F by lem(A)
    close
}
"#;
    let r = expect(src, "checked");
    let reopened = facts(&r)
        .iter()
        .find(|f| f["scope"] == 3 && f["formula"] == "F")
        .unwrap();
    assert_eq!(reopened["conditional_inputs"][0]["body"], 1);
    expect(&src.replace("    F by lem(A)\n", ""), "checked");
    let joined = src.replace(
        "    if A { F by yes } else {}\n    if A {} else { F by no }",
        "    if A { F by yes } else { F by no }",
    );
    expect(&joined, "checked");
}

#[test]
fn single_armed_cases_are_valid_and_else_must_be_last() {
    let src = r#"predicate A
predicate F
postulate spec seed { F }
spec t { F }
proof t {
    cases {
        A {}
        else {}
    }
    F by seed
    close
}
"#;
    expect(src, "checked");
    let one = src.replace("        else {}\n", "");
    let reply = expect(&one, "checked");
    let scopes = reply["scope"]["tree"]["scopes"].as_array().unwrap();
    assert_eq!(scopes.iter().filter(|s| s["kind"] == "arm").count(), 1);
    let arm = scopes.iter().find(|s| s["kind"] == "arm").unwrap();
    assert_eq!(arm["form"], "cases");
    assert_eq!(arm["assumptions"].as_array().unwrap().len(), 1);

    for broken in [
        src.replace("        else {}\n", "        else {}\n        else {}\n"),
        src.replace("        else {}\n", "        else {}\n        A {}\n"),
        src.replace("A {}", "A { close }"),
    ] {
        reject(&broken);
    }
}

#[test]
fn lexical_cursor_keeps_future_facts_private_and_does_not_change_verdict() {
    let src = ROUTE
        .replace("predicate A", "// λ\npredicate A")
        .replace('\n', "\r\n");
    let line = "F by first";
    let before = src.find(line).unwrap();
    let after = before + line.len();
    let else_before = src.find("F by fallback").unwrap();
    let root_after = src.rfind("    close").unwrap();
    let previous = inspect(&src, before);
    let written = inspect(&src, after);
    let sibling = inspect(&src, else_before);
    let restored = inspect(&src, root_after);
    for reply in [&previous, &written, &sibling, &restored] {
        assert_eq!(reply["status"], "checked", "{reply}");
    }
    let authored = |reply: &Value| {
        facts(reply)
            .iter()
            .filter(|row| row["formula"] == "F")
            .count()
    };
    assert_eq!(authored(&previous), 0);
    assert_eq!(authored(&written), 1);
    assert_eq!(authored(&sibling), 5);
    assert!(!root_fact(&sibling, "F"));
    assert!(root_fact(&restored, "F"));
    let arm_rows = restored["scope"]["tree"]["scopes"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|s| s["kind"] == "arm")
        .collect::<Vec<_>>();
    assert_eq!(arm_rows.len(), 5, "{restored}");
    let byte_span = |value: &Value| {
        let boundary = |k: &str| value[k].as_u64().unwrap() as usize;
        boundary("start")..boundary("end")
    };
    let first = arm_rows[0];
    assert_eq!(first["form"], "cases");
    assert!(!first["heading"].as_str().unwrap().is_empty());
    assert!(src[byte_span(&first["heading_span"])].contains('A'));
    let body = byte_span(&first["body_span"]);
    assert!(body.start <= before && after <= body.end, "{first}");
    let assumption_formulas = |scope: &Value| {
        scope["assumptions"]
            .as_array()
            .unwrap()
            .iter()
            .map(|id| {
                facts(&restored)
                    .iter()
                    .find(|row| &row["id"] == id)
                    .unwrap()["formula"]
                    .clone()
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(assumption_formulas(first), ["A"]);
    let second = arm_rows[1];
    assert_eq!(second["block_id"], first["block_id"]);
    let assumptions = assumption_formulas(second);
    assert!(assumptions.contains(&Value::from("B")));
    assert!(assumptions.contains(&Value::from("not A")));
    assert!(assumptions.len() == 2, "{assumptions:?}");
    let unicode_inside = src.find('λ').unwrap() + 1;
    let invalid = inspect(&src, unicode_inside);
    assert_eq!(invalid["status"], "invalid");
}

#[test]
fn gray_arm_clears_only_when_a_useful_row_arrives() {
    let source = r#"predicate P
predicate Q
predicate Useful
postulate spec link { P iff (P and Q) }
postulate spec seed { Useful }
spec t { P or not P }
proof t {
    P iff (P and Q) by link
    if P {} else {
        Useful by seed
    }
    P or not P by lem(P)
    close
}
"#;
    let pos = source.find("Useful by seed").unwrap();
    let before = inspect(source, pos);
    let after = inspect(source, pos + "Useful by seed".len());
    assert_eq!(before["status"], "checked", "{before}");
    assert_eq!(after["status"], "checked", "{after}");
    let gray = |reply: &Value| {
        reply["scope"]["tree"]["scopes"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|s| s["kind"] == "arm")
            .map(|s| s["gray"].as_bool().unwrap())
            .collect::<Vec<_>>()
    };
    assert_eq!(gray(&before), [false, true]);
    assert_eq!(gray(&after), [false, false]);
}

#[test]
fn island_can_cite_the_unit_clause_of_the_iff_with_or_without_arms() {
    let src = r#"// Knights always tell the truth, knaves always lie. Ada and Bo live on the island.
// Ada() means "Ada is a knight". Bo says: "Ada and I are the same kind."
// Ada says: "At least one of us is a knave."
predicate Ada()
predicate Bo()

postulate spec boSays { Bo() iff (Ada() iff Bo()) }
postulate spec adaSays { Ada() iff (not Ada() or not Bo()) }

spec island { Ada() and not Bo() }
proof island {
    Ada() iff (not Ada() or not Bo()) by adaSays

    if Ada() {
      not Bo() by Ada()
    } else {
      false by Ada() and Bo()
    }

    Ada() and not Bo() by Ada()
    close
}
"#;
    let reply = expect(src, "checked");
    let lifted = facts(&reply)[7..10].iter().map(|row| &row["formula"]);
    let lifted: Vec<_> = lifted.collect();
    assert_eq!(lifted, ["Ada", "not Ada or not Bo", "not Bo"]);
    let conclusion = &facts(&reply)[10];
    assert_eq!(conclusion["formula"], "Ada and not Bo");
    assert_eq!(conclusion["cited"], serde_json::json!([7]));
    let mut shorter = src.to_string();
    shorter.replace_range(
        src.find("if Ada").unwrap()..src.find("Ada() and not Bo() by").unwrap(),
        "",
    );
    let direct = expect(&shorter, "checked");
    assert_eq!(facts(&direct)[1]["cited"], serde_json::json!([0]));
}
