//! A reply does not depend on what the judge was asked before.
use caffeine_propagator::deaf;
use caffeine_view::check_source;
use std::fs;
use std::path::Path;

// A line in the first inner `if` once left what the second one needed.
const STATE: &str = "sort S function f(S) -> S
    predicate A predicate B predicate P
    postulate spec r0(x: S, y: S) { y = f(x) or A }
    postulate spec r1(x: S, y: S) { f(x) = y or B }
    spec t(a: S) { a = f(f(a)) or A }
    proof t { f(a) = a or B by r1(a, a)
        if B {
            if P { a = f(f(a)) or A by r0(f(a), a) }
            if not P { a = f(f(a)) or A by r0(f(a), a) } }
        close }";

// A line, a note and a closed branch ask for the form of a value. Later lines
// have circles of their own.
const FORMS: &str = "sort Thing
    data List { Empty, Cons(head: Thing, tail: List) }
    predicate P(List) predicate G
    postulate spec g { G }
    postulate spec any(t: List) { G }
    spec s(t: List, u: List, x: Thing) { G and not (t = Cons(x, u) and u = Cons(x, t)) }
    proof s {
        G by any(tail(t))
        if t = Cons(x, u) { G by any(tail(u))
            if u = Cons(x, t) { false by u = Cons(x, t) }
            if u = t { P(u) by u = t } }
        match t, u { Cons(y, r), Empty { G by g } Empty, _ { G by any(tail(t)) } else { G by g } }
        close }";

fn folder(name: &str) -> impl Iterator<Item = String> {
    let folder = Path::new(env!("CARGO_MANIFEST_DIR")).join(name);
    let files = fs::read_dir(folder).unwrap();
    files.map(|file| fs::read_to_string(file.unwrap().path()).unwrap())
}

// `STEPS_FILES` names a list of more files.
#[test]
fn a_reply_does_not_depend_on_earlier_questions() {
    let mut sources = vec![STATE.to_owned(), FORMS.to_owned()];
    for name in [
        "../../examples",
        "../../tests/match/checks",
        "../../tests/match/refused",
    ] {
        sources.extend(folder(name));
    }
    if let Ok(list) = std::env::var("STEPS_FILES") {
        let files = fs::read_to_string(list).unwrap();
        sources.extend(
            files
                .lines()
                .filter_map(|file| fs::read_to_string(file).ok()),
        );
    }
    for source in sources {
        let at = source.rfind("close").unwrap_or(source.len());
        let kept = check_source(&source, at);
        deaf::ANEW.set(true);
        let anew = check_source(&source, at);
        deaf::ANEW.set(false);
        assert!(kept == anew, "{source}\n{kept}\n{anew}");
    }
}
