//! The judge alone accepts. Make it refuse at one step of an accepted
//! proof: that line, case, or goal must then be refused as well.
use crate::core::deaf;
use crate::program::Program;

// Every way to state something, once.
const HERE: &str = "sort T function c -> T
    predicate A predicate B predicate F predicate G
    postulate spec ab { A or B }
    postulate spec af { A implies F }
    postulate spec bf { B implies F }
    postulate spec ag { A iff G }
    postulate spec f { F }
    spec inner { A implies A and F }
    proof inner { assume A
        F by af
        close }
    spec t { (A implies (F and G)) and (c = c or A) }
    proof t {
        A or B by ab
        A implies F by af
        B implies F by bf
        A iff G by ag
        unpack A iff G
        c = c by refl
        cases {
            A { B implies F by B implies F
                F by A
                G or F by F }
            B { if A { F by A } else { F by f }
                G or F by F }
        }
        F by A or B
        if G { A by A iff G
            F or G or A by f
            unrestrict F or G or A } else { }
        B implies F by F
        F by lem(G)
        assume A
        G by A
        close }";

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

thread_local! {
    /// Ask a judge that has seen no question before.
    pub(super) static ANEW: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

fn checked(source: &str) -> bool {
    lifted(source).is_some()
}

// How many rows left their block, if the program passes.
fn lifted(source: &str) -> Option<usize> {
    let mut program = Program::default();
    program.run(source).ok()?;
    let blocks = program.proofs.iter().flat_map(|proof| &proof.blocks);
    Some(blocks.map(|block| block.lifted.len()).sum())
}

fn folder(name: &str) -> impl Iterator<Item = String> {
    let folder = concat!(env!("CARGO_MANIFEST_DIR"), "/").to_owned() + name;
    let files = std::fs::read_dir(folder).unwrap();
    files.map(|file| std::fs::read_to_string(file.unwrap().path()).unwrap())
}

fn examples() -> Vec<String> {
    folder("../examples/steps")
        .chain([HERE.to_owned()])
        .filter(|source| checked(source))
        .collect()
}

#[test]
fn nothing_passes_a_judge_that_refuses() {
    assert!(lifted(HERE).is_some_and(|rows| rows > 1));
    let examples = examples();
    assert!(examples.len() > 15, "{}", examples.len());
    for source in &examples {
        let (all, steps) = deaf::run(None, || lifted(source));
        let judged = steps
            .iter()
            .filter(|kind| !matches!(**kind, "assume" | "heading" | "close"));
        assert!(judged.count() > 0, "{steps:?}");
        for (at, kind) in steps.into_iter().enumerate() {
            // An opening supposes. What follows from it is a later line.
            if matches!(kind, "assume" | "heading" | "close") {
                continue;
            }
            let (left, _) = deaf::run(Some(at), || lifted(source));
            // A block refuses nothing, but it must lift less.
            let judged = left.is_none() || matches!(kind, "cover" | "lift") && left < all;
            assert!(judged, "step {at}, a {kind}, was not judged:\n{source}");
        }
    }
}

// Every reply, and the work left, with a judge kept from line to line or
// made anew for each question. `STEPS_FILES` names a list of more files.
#[test]
fn a_verdict_does_not_depend_on_earlier_questions() {
    let mut sources = examples();
    sources.push(STATE.to_owned());
    assert!(checked(FORMS));
    sources.push(FORMS.to_owned());
    sources.extend(folder("tests/match/checks").chain(folder("tests/match/refused")));
    if let Ok(list) = std::env::var("STEPS_FILES") {
        let files = std::fs::read_to_string(list).unwrap();
        let files = files
            .lines()
            .filter_map(|file| std::fs::read_to_string(file).ok());
        sources.extend(files);
    }
    let judged = |source: &str, anew: bool| {
        ANEW.set(anew);
        let mut program = Program::default();
        let error = program.run(source).err().map(|e| (e.span, e.message));
        let left = |p: &crate::replay::Proof| (p.facts.len(), p.work, p.lifting);
        let left: Vec<_> = program.proofs.iter().map(left).collect();
        let at = source.rfind("close").unwrap_or(source.len());
        let reply = crate::check_source(source, at);
        ANEW.set(false);
        (error, left, reply)
    };
    for source in sources {
        let (kept, anew) = (judged(&source, false), judged(&source, true));
        assert_eq!(kept.0, anew.0, "{source}");
        assert_eq!(kept.1, anew.1, "{source}");
        assert!(kept.2 == anew.2, "{source}\n{}\n{}", kept.2, anew.2);
    }
}
