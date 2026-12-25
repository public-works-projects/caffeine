#![forbid(unsafe_code)]
//! Goals about data types: when a proof needs a `match`, and how it reads.
use caffeine_discovery::Observation;
use caffeine_front::service::suggest_steps_source;
use caffeine_steps::check_source;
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
    let raw = suggest_steps_source(source, |script| {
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
    words.join(" ").strip_suffix(" close }").unwrap().to_owned()
}

#[test]
fn each_form_has_its_case_and_short_names() {
    assert_eq!(
        proof(&format!("{OUTCOME}    close\n}}\n"), &ASKED),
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
    close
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
    close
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
    close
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
    close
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
    close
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
def same(p: List) -> List {
    same(Empty) = Empty
    same(More(r)) = More(same(r))
}
spec goal(p: List) { same(p) = p }
proof goal {
    close
}
";
    let raw = suggest_steps_source(source, |_| panic!("asked Z3"));
    let reply: Value = serde_json::from_str(&raw).unwrap();
    assert!(reply["proposal"].is_null());
    let told = reply["error"].as_str().unwrap_or_else(|| panic!("{reply}"));
    assert!(told.starts_with("The finder does not know `def`"), "{told}");
}
