#![forbid(unsafe_code)]
//! Goals about data types: when a proof needs a `match`, and how it reads.
use caffeine_harness::Observation;
use caffeine_harness::suggest_source;
use caffeine_view::check_source;
use serde_json::Value;

const OUTCOME: &str = "sort Int
data Outcome { Worked(answer: Int), Failed(code: Int), Cancelled }
predicate Clean(Outcome)
predicate Known(Int)
postulate spec worked(a: Int) { Clean(Worked(a)) }
postulate spec failed(c: Int) { Known(c) implies Clean(Failed(c)) }
postulate spec codes(o: Outcome) { o is Failed implies Known(code(o)) }
postulate spec cancelled { Clean(Cancelled) }
spec goal(o: Outcome) { Clean(o) }
proof goal {
    allow worked, failed, codes, cancelled
";
const ASKED: [&str; 3] = [
    "requested (r0 (p0 v0))",
    "requested (r1 (p1 v0))",
    "requested (r2 v0)",
];

/// The reply, and what was sent to Z3.
fn asked(source: &str, events: &[&str]) -> (Value, String) {
    let mut sent = String::new();
    let raw = suggest_source(source, |script| {
        sent += &script;
        Ok(Observation {
            output: "unsat\n".into(),
            events: events.iter().map(ToString::to_string).collect(),
            ..Default::default()
        })
    });
    (serde_json::from_str(&raw).unwrap(), sent)
}

/// The checked proof after its `allow` line, with single spaces.
fn proof(source: &str, events: &[&str]) -> String {
    let (reply, _) = asked(source, events);
    let text = reply["proposal"].as_str();
    let text = text.unwrap_or_else(|| panic!("{reply}"));
    let checked: Value = serde_json::from_str(&check_source(text, 0)).unwrap();
    assert_eq!(checked["checked"], true, "{text}");
    assert_eq!(reply["explained"], true, "{text}");
    let start = text.rfind("allow").unwrap();
    let (_, text) = text[start..].split_once('\n').unwrap();
    let words: Vec<_> = text.split_whitespace().collect();
    words.join(" ").strip_suffix(" done }").unwrap().to_owned()
}

#[test]
fn each_form_has_its_case_and_short_names() {
    assert_eq!(
        proof(&format!("{OUTCOME}    done\n}}\n"), &ASKED),
        "match o { Worked(a) { Clean(o) by worked(a) } \
         Failed(c) { Known(c) by codes(o) Clean(o) by failed(c) } \
         Cancelled { Clean(o) by cancelled } }"
    );
}

#[test]
fn a_match_of_the_page_keeps_its_names_and_gets_its_missing_forms() {
    let body = "    match o {
        Failed(number) {
            Known(number) by codes(o)
        }
        Cancelled { }
    }
    done
}
";
    assert_eq!(
        proof(&format!("{OUTCOME}{body}"), &ASKED),
        "match o { Failed(number) { Known(number) by codes(o) Clean(o) by failed(number) } \
         Cancelled { Clean(o) by cancelled } \
         Worked(a) { Clean(o) by worked(a) } }"
    );
}

#[test]
fn forms_with_the_same_lines_share_an_else() {
    let source = "data Day { Mon, Tue, Wed, Sat }
predicate Open(Day)
postulate spec work(d: Day) { not d = Sat implies Open(d) }
postulate spec sat { Open(Sat) }
spec goal(d: Day) { Open(d) }
proof goal {
    allow work, sat
    done
}
";
    assert_eq!(
        proof(source, &["requested (r0 v0)"]),
        "match d { Sat { Open(d) by sat } else { Open(d) by work(d) } }"
    );
}

#[test]
fn a_part_that_all_forms_share_leaves_the_match() {
    let source = "sort State
data Outcome { Worked(state: State), Failed(state: State) }
predicate Clean(State)
predicate Fine(Outcome)
postulate spec worked(s: State) { Fine(Worked(s)) implies Clean(s) }
postulate spec failed(s: State) { Fine(Failed(s)) implies Clean(s) }
spec goal(o: Outcome) { Fine(o) implies Clean(state(o)) }
proof goal {
    allow worked, failed
    done
}
";
    let events = ["requested (r0 (p0 v0))", "requested (r1 (p1 v0))"];
    assert_eq!(
        proof(source, &events),
        "assume Fine(o) match o { Worked(s) { Clean(s) by worked(s) } \
         Failed(s) { Clean(s) by failed(s) } }"
    );
    let (_, sent) = asked(source, &events);
    assert!(
        sent.contains("(declare-datatypes ((t0 0)) (((s3 (p0 t1)) (s1 (p1 t1)))))"),
        "{sent}"
    );
    assert!(sent.contains("(= (q0 (s3 v0)) v0) :qid d"), "{sent}");
}

#[test]
fn a_part_is_never_written_where_its_form_is_not_known() {
    let source = "sort Int
data Outcome { Worked(answer: Int), Cancelled }
predicate Fine
postulate spec any(n: Int) { Fine }
spec goal(o: Outcome) { Fine }
proof goal {
    allow any
    done
}
";
    let (reply, _) = asked(source, &["requested (r0 (p0 v0))"]);
    assert!(reply["proposal"].is_null(), "{reply}");
}

#[test]
fn a_form_that_cannot_be_ends_in_false() {
    let source = "sort Int
data List { Empty, Cons(head: Int, tail: List) }
function back(List) -> List
postulate spec more(x: Int, r: List) { back(Cons(x, r)) = Cons(x, back(r)) }
spec goal(p: List) { back(p) = Empty implies p = Empty }
proof goal {
    allow more
    done
}
";
    let text = proof(source, &["requested (r0 (p0 v0) (p1 v0))"]);
    assert_eq!(
        text,
        "assume back(p) = Empty match p { Empty { p = Empty by p = Empty } \
         Cons(h, t) { back(p) = Cons(h, back(t)) by more(h, t) \
         false by back(p) = Empty and back(p) = Cons(h, back(t)) } }"
    );
}

#[test]
fn a_proof_with_definitions_is_left_alone_and_told_so() {
    let source = "data List { Empty, More(rest: List) }
function same(List) -> List
def spec same(p: List) {
    same(Empty) = Empty
}
def spec sameMore(r: List) {
    same(More(r)) = More(same(r))
}
spec goal(p: List) { same(p) = p }
proof goal {
    done
}
";
    let raw = suggest_source(source, |_| panic!("asked Z3"));
    let reply: Value = serde_json::from_str(&raw).unwrap();
    assert!(reply["proposal"].is_null());
    let told = reply["error"].as_str().unwrap_or_else(|| panic!("{reply}"));
    assert!(told.starts_with("This file has definitions."), "{told}");
}

#[test]
fn a_premise_about_the_form_needs_no_match() {
    let source = |premise: &str| {
        format!(
            "data Day {{ Mon, Tue }}
predicate P(Day)
postulate spec tue {{ P(Tue) }}
spec goal(d: Day) {{ {premise} implies P(d) }}
proof goal {{
    allow tue
    done
}}
"
        )
    };
    for premise in ["d is Tue", "d = Tue", "not d is Mon"] {
        let found = proof(&source(premise), &[]);
        assert_eq!(found, format!("assume {premise} P(d) by tue"));
    }
}

#[test]
fn a_rule_may_speak_of_forms_inside_forms() {
    let source = "data Way { Stop, Step }
data Tree { Leaf(way: Way) }
predicate G(Tree)
postulate spec stop { G(Leaf(Stop)) }
postulate spec step { G(Leaf(Step)) }
spec goal(t: Tree) { G(t) }
proof goal {
    allow stop, step
    done
}
";
    assert_eq!(
        proof(source, &[]),
        "match t { Leaf(w) { match w { Stop { G(t) by stop } Step { G(t) by step } } } }"
    );
}

#[test]
fn a_type_with_one_form_is_opened_once() {
    let source = "sort Thing
data Path { Stop }
data Tree { Leaf(name: Thing, path: Path) }
predicate K(Path)
predicate G(Tree)
postulate spec leaf(x: Thing, p: Path) { K(p) implies G(Leaf(x, p)) }
postulate spec all(p: Path) { K(p) }
spec goal(t: Tree) { G(t) }
proof goal {
    allow leaf, all
    done
}
";
    let events = ["requested (r0 (p0 v0) (p1 v0))", "requested (r1 (p1 v0))"];
    assert_eq!(
        proof(source, &events),
        "match t { Leaf(n, p) { K(p) by all(p) G(t) by leaf(n, p) } }"
    );
}

#[test]
fn two_values_get_one_match_each() {
    let source = "sort Thing
data Box { Full(a: Thing, b: Thing, c: Thing) }
data Bit { On, Off }
predicate G(Box)
predicate H(Bit)
postulate spec full(x: Thing, y: Thing, z: Thing) { G(Full(x, y, z)) }
postulate spec on { H(On) }
postulate spec off { H(Off) }
spec goal(u: Box, w: Bit) { G(u) and H(w) }
proof goal {
    allow full, on, off
    done
}
";
    assert_eq!(
        proof(source, &["requested (r0 (p0 v0) (p1 v0) (p2 v0))"]),
        "match w { On { H(w) by on } Off { H(w) by off } } \
         match u { Full(a, b, c) { G(u) by full(a, b, c) } }"
    );
}

#[test]
fn an_assume_keeps_the_premise_as_it_is_written() {
    let source = "predicate A
predicate B
predicate C
postulate spec ac { A implies C }
postulate spec cb { C implies B }
spec goal { (A and C and A) implies B }
proof goal {
    allow ac, cb
    done
}
";
    let found = proof(source, &[]);
    assert!(found.contains("assume A and C and A "), "{found}");
}

#[test]
fn an_empty_case_is_filled_under_one_part_of_the_goal() {
    let source = "predicate A
predicate B
predicate D
predicate E
postulate spec r0 { not E iff (A iff D) }
postulate spec r1 { B or E }
postulate spec r2 { (D or not B) implies not A }
spec goal { (not E implies not D) and (not D implies B) }
proof goal {
    allow r0, r1, r2
    cases {
        A {
        }
    }
}
";
    let found = proof(source, &[]);
    let filled = "assume not E cases { A { (D or not B) implies not A by r2 not D by A } else { ";
    assert!(found.starts_with(filled), "{found}");
    // The other part has a block of its own, below both suppositions.
    assert!(found.contains(" assume not D if E { "), "{found}");
}

#[test]
fn a_proof_that_uses_its_own_statement_is_left_alone_and_told_so() {
    let source = "data List { Empty, More(rest: List) }
predicate Fine(List)
postulate spec more(p: List) { Fine(p) implies Fine(More(p)) }
postulate spec none { Fine(Empty) }
spec goal(p: List) { Fine(p) }
proof goal {
    decreases p
    allow more, none
    done
}
";
    let raw = suggest_source(source, |_| panic!("asked Z3"));
    let reply: Value = serde_json::from_str(&raw).unwrap();
    assert!(reply["proposal"].is_null());
    let told = reply["error"].as_str().unwrap_or_else(|| panic!("{reply}"));
    assert!(told.contains("uses its own statement"), "{told}");
}

#[test]
fn numbers_are_left_alone() {
    let source = "predicate P(Int) spec s(a: Int) { P(a + 1) } proof s {\n    done\n}\n";
    let reply = suggest_source(source, |_| panic!("nothing to ask"));
    let reply: Value = serde_json::from_str(&reply).unwrap();
    assert_eq!(reply["proposal"], Value::Null);
    let error = reply["error"].as_str().unwrap();
    assert!(error.starts_with("This file has whole numbers."), "{error}");
}
