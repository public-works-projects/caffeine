use super::*;
use caffeine_language::syntax::Term;
use caffeine_language::types::Type;

fn term<'a>(terms: &mut Terms<'a>, at: usize, depth: usize) -> Node {
    let names = ["a", "b", "c", "d"];
    let mut term = Term {
        name: Symbol::sign(names[at % 4]),
        args: None,
        short: None,
    };
    for level in 0..depth {
        let other = Term {
            name: Symbol::sign(names[(at >> level) % 4]),
            args: None,
            short: None,
        };
        term = match (at >> (2 + level)) % 2 {
            0 => Term {
                name: Symbol::sign("f"),
                args: Some(vec![term]),
                short: None,
            },
            _ => Term {
                name: Symbol::sign("g"),
                args: Some(vec![term, other]),
                short: None,
            },
        };
    }
    terms.add(&term)
}

// Both ways of explaining give equations that join the two terms, and
// none from further in than `joined` says.
#[test]
fn an_explanation_is_enough() {
    let mut seed = 7_usize;
    let mut next = move |n: usize| {
        seed = seed
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        (seed >> 33) % n
    };
    // In the second half `g(x, y)` is a form and `f(..)` its first part.
    let mut data = Forms::default();
    data.declare("K");
    for (name, parts) in [
        ("g", vec![("f", Type::plain("K")), ("h", Type::plain("K"))]),
        ("a", vec![]),
    ] {
        data.add(name, "K", parts);
    }
    for round in 0..600 {
        let forms = if round < 300 {
            &Forms::default()
        } else {
            &data
        };
        let mut terms = Terms::default();
        let nodes: Vec<_> = (0..14)
            .map(|_| term(&mut terms, next(256), next(4)))
            .collect();
        let mut equations: Vec<_> = (0..9)
            .map(|i| (next(3), i, nodes[next(14)], nodes[next(14)]))
            .collect();
        equations.sort_unstable();
        let mut classes = Classes::new(&terms, &equations, forms, usize::MAX);
        for (&left, &right) in nodes.iter().flat_map(|a| nodes.iter().map(move |b| (a, b))) {
            if classes.class(left) != classes.class(right) {
                continue;
            }
            let (mut short, mut first) = (BTreeSet::new(), BTreeSet::new());
            classes.explain(left, right, &mut short);
            classes.explain_first(vec![(left, right, 0)], &mut first);
            for found in [short, first] {
                let used = equations.iter().filter(|one| found.contains(&one.1));
                let used: Vec<_> = used.copied().collect();
                let level = used.iter().map(|one| one.0).max().unwrap_or(0);
                assert!(level <= classes.joined(left, right));
                let again = Classes::new(&terms, &used, forms, usize::MAX);
                // With two forms in one class only the clash counts.
                let same = again.class(left) == again.class(right);
                assert!(same || !again.clashes.is_empty());
            }
        }
    }
}
