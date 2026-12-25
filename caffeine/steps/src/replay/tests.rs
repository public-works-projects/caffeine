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
        F by A or B
        F by cases {
            A { F by A }
            B { if A { } else { F by f }
                F by lem(A) }
        }
        if G { A by A iff G
            F or G by f
            unrestrict F or G } else { }
        B implies F by F
        F by lem(G)
        assume A
        G by A
        close }";

fn checked(source: &str) -> bool {
    Program::default().run(source).is_ok()
}

fn examples() -> Vec<String> {
    let folder = concat!(env!("CARGO_MANIFEST_DIR"), "/../examples/steps");
    let files = std::fs::read_dir(folder).unwrap();
    let files = files.map(|file| std::fs::read_to_string(file.unwrap().path()).unwrap());
    files
        .chain([HERE.to_owned()])
        .filter(|source| checked(source))
        .collect()
}

#[test]
fn nothing_passes_a_judge_that_refuses() {
    assert!(checked(HERE));
    let examples = examples();
    assert!(examples.len() > 15, "{}", examples.len());
    for source in &examples {
        let (_, steps) = deaf::run(None, || checked(source));
        let judged = steps
            .iter()
            .filter(|kind| !matches!(**kind, "assume" | "heading" | "close"));
        assert!(judged.count() > 0, "{steps:?}");
        for (at, kind) in steps.into_iter().enumerate() {
            // An opening supposes. What follows from it is a later line.
            if matches!(kind, "assume" | "heading" | "close") {
                continue;
            }
            let (passed, _) = deaf::run(Some(at), || checked(source));
            assert!(!passed, "step {at}, a {kind}, was not judged:\n{source}");
        }
    }
}
