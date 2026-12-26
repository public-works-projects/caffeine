//! The judge alone accepts. Make it refuse at one step of an accepted
//! proof: that line, case, or goal must then be refused as well.
use crate::program::Program;
use caffeine_propagator::deaf;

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
    folder("../../examples")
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

// Every verdict, and the work left, with a judge kept from line to line or
// made anew for each question. `STEPS_FILES` names a list of more files.
#[test]
fn a_verdict_does_not_depend_on_earlier_questions() {
    let mut sources = examples();
    sources.push(STATE.to_owned());
    assert!(checked(FORMS));
    sources.push(FORMS.to_owned());
    sources.extend(folder("../../tests/match/checks").chain(folder("../../tests/match/refused")));
    if let Ok(list) = std::env::var("STEPS_FILES") {
        let files = std::fs::read_to_string(list).unwrap();
        let files = files
            .lines()
            .filter_map(|file| std::fs::read_to_string(file).ok());
        sources.extend(files);
    }
    let judged = |source: &str, anew: bool| {
        deaf::ANEW.set(anew);
        let mut program = Program::default();
        let error = program.run(source).err().map(|e| (e.span, e.message));
        let left = |p: &crate::replay::Proof| (p.facts.len(), p.work);
        let left: Vec<_> = program.proofs.iter().map(left).collect();
        deaf::ANEW.set(false);
        (error, left)
    };
    for source in sources {
        let (kept, anew) = (judged(&source, false), judged(&source, true));
        assert_eq!(kept.0, anew.0, "{source}");
        assert_eq!(kept.1, anew.1, "{source}");
    }
}

// Nested terms that all come to be equal. What this costs is counted, and
// one allowance is shared by all proofs of a file.
#[test]
fn many_equal_terms_stay_cheap_and_one_limit_holds_for_the_file() {
    let mut lines = String::new();
    for i in 0..60 {
        let (a, b, c) = (i % 7, (i * 3 + 1) % 7, (i * 5 + 2) % 7);
        lines += &format!(
            "Q(g(f(x{a}), g(x{b}, x{c})), f(f(x{b}))) by q(g(f(x{a}), g(x{b}, x{c})), f(f(x{b})))\n"
        );
        lines += &format!("g(x{a}, f(x{b})) = x{c} by e(g(x{a}, f(x{b})), x{c})\n");
    }
    let source = format!(
        "sort S function f(S) -> S function g(S, S) -> S predicate Q(S, S)
        postulate spec e(x: S, y: S) {{ x = y }} postulate spec q(x: S, y: S) {{ Q(x, y) }}
        spec t(x0: S, x1: S, x2: S, x3: S, x4: S, x5: S, x6: S) {{ x0 = x0 }}
        proof t {{
{lines}close }}
        spec u(x: S) {{ f(x) = x }} proof u {{ f(x) = x by e(f(x), x)
        close }}"
    );
    let mut program = Program::default();
    let error = program.run(&source).err();
    assert!(error.is_none(), "{:?}", error.map(|e| e.message));
    let left = |at: usize| program.proofs[at].work;
    let whole = caffeine_propagator::FILE;
    assert!(whole - left(0) < 4_000_000, "{}", whole - left(0));
    assert!(left(1) < left(0));
    let mut core = caffeine_propagator::Core::default();
    core.place((None, None), &[]);
    core.allowance.0 = 1;
    let claim = caffeine_language::syntax::Formula::False;
    let line = || caffeine_propagator::Line {
        claim: &claim,
        reason: caffeine_propagator::Reason::Local(&claim),
        floor: 0,
        usable: &|_, _| true,
    };
    for _ in 0..2 {
        assert!(core.judge(&[0], line(), &mut 1000).is_err());
        assert!(crate::replay::Proof::limit(&core, "").starts_with("This file"));
    }
}

// Working out what each proof may cite counts like the lines of proofs.
#[test]
fn a_long_chain_of_proofs_counts() {
    let left = |proofs: usize| {
        let mut source = String::from("predicate P postulate spec t0 { P }\n");
        for at in 1..=proofs {
            source += &format!(
                "spec t{at} {{ P }}\nproof t{at} {{ P by t{}\nclose }}\n",
                at - 1
            );
        }
        let mut program = Program::default();
        assert!(program.run(&source).is_ok());
        caffeine_propagator::FILE - program.proofs[proofs - 1].work
    };
    assert!(left(400) > 400 * 400);
    assert!(left(400) < caffeine_propagator::FILE / 4);
}
