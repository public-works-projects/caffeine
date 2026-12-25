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
