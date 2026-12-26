use super::*;
use caffeine_language::syntax::{Atom, Formula as F, Term};
use caffeine_language::types::{Symbol, Type};

const NAMES: [&str; 4] = ["A", "B", "C", "D"];

struct Random(u64);

impl Random {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        usize::try_from(self.0 >> 33).unwrap() % n
    }

    fn formula(&mut self, depth: usize) -> F<'static> {
        let inner = |r: &mut Self| Box::new(r.formula(depth - 1));
        match self.below(if depth == 0 { 2 } else { 9 }) {
            0 | 1 => atom(self.below(4)),
            2 => F::Not(inner(self)),
            3 | 4 => F::Implies(inner(self), inner(self)),
            5 => F::Iff(inner(self), inner(self)),
            6 | 7 => F::Or(vec![*inner(self), *inner(self)]),
            _ => F::And(vec![*inner(self), *inner(self)]),
        }
    }
}

fn atom(id: usize) -> F<'static> {
    F::Atomic(Atom::Predicate(Term {
        name: Symbol::sign(NAMES[id]),
        args: Some(vec![]),
        short: None,
    }))
}

fn truth(f: &F, row: usize) -> bool {
    match f {
        F::Atomic(Atom::Predicate(term)) => {
            row >> NAMES.iter().position(|n| *n == term.name.text()).unwrap() & 1 == 1
        }
        F::Atomic(Atom::Equal(..) | Atom::Is(..)) => unreachable!(),
        F::False => false,
        F::Not(f) => !truth(f, row),
        F::And(fs) => fs.iter().all(|f| truth(f, row)),
        F::Or(fs) => fs.iter().any(|f| truth(f, row)),
        F::Implies(a, b) => !truth(a, row) || truth(b, row),
        F::Iff(a, b) => truth(a, row) == truth(b, row),
    }
}

// A nested path H0 > H1 > H2 beside a second branch K.
struct World {
    core: Core<'static>,
    above: Vec<Vec<usize>>,
    // Each row with the suppositions of its place.
    rows: Vec<(usize, F<'static>)>,
}

impl World {
    fn new(random: &mut Random) -> Self {
        let mut world = Self {
            core: Core::default(),
            above: vec![vec![], vec![0], vec![0, 1], vec![0]],
            rows: vec![],
        };
        for place in 0..4 {
            let parent = world.above[place].last().copied();
            if parent.is_none() {
                world.core.place((None, None), &[]);
                continue;
            }
            let f = random.formula(1);
            world.core.place((parent, None), &[(&f, world.rows.len())]);
            world.rows.push((place, f));
        }
        for _ in 0..2 + random.below(4) {
            let (place, f) = (random.below(4), random.formula(2));
            world.core.post(place, &f, world.rows.len());
            world.rows.push((place, f));
        }
        world
    }

    // None if the work ran out, else the place if the line is proven.
    fn ask(
        &mut self,
        leaf: usize,
        rule: &F<'static>,
        claim: &F<'static>,
        work: &mut usize,
    ) -> Option<Option<usize>> {
        let above = &self.above;
        let own: Vec<_> = self.rows.iter().map(|r| r.0).collect();
        let line = Line {
            claim,
            reason: Reason::Rule(rule),
            floor: 0,
            usable: &|row, at| own[row] == at || above[at].contains(&own[row]),
        };
        let answer = self.core.judge(&[leaf], line, false, work).ok()?.remove(0);
        Some(match answer.verdict {
            Verdict::Proven { place, .. } => Some(place),
            _ => None,
        })
    }

    fn suppositions(&self, place: usize) -> impl Iterator<Item = &F<'static>> {
        self.rows[..3]
            .iter()
            .filter(move |(at, _)| *at == place || self.above[place].contains(at))
            .map(|(_, f)| f)
    }

    // One row as it can be used anywhere.
    fn conditional(&self, id: usize, row: usize) -> bool {
        let (place, f) = &self.rows[id];
        id < 3 || self.suppositions(*place).any(|h| !truth(h, row)) || truth(f, row)
    }

    fn entails(&self, place: usize, used: &[usize], rule: Option<&F>, claim: &F) -> bool {
        (0..16).all(|row| {
            self.suppositions(place).any(|h| !truth(h, row))
                || used.iter().any(|&id| !self.conditional(id, row))
                || rule.is_some_and(|f| !truth(f, row))
                || truth(claim, row)
        })
    }
}

#[test]
fn every_proven_line_is_true_at_its_place_from_the_listed_rows_alone() {
    let mut random = Random(0x9e37_79b9_7f4a_7c15);
    let mut proven = 0;
    for _ in 0..4000 {
        let mut world = World::new(&mut random);
        let claim = random.formula(2);
        let (named, written) = (random.formula(2), random.below(world.rows.len()));
        let written = world.rows[written].1.clone();
        for (rule, reason) in [
            (Some(&named), Reason::Rule(&named)),
            (None, Reason::Local(&written)),
        ] {
            let above = world.above.clone();
            let own: Vec<_> = world.rows.iter().map(|r| r.0).collect();
            let line = Line {
                claim: &claim,
                reason,
                floor: 0,
                usable: &|row, at| own[row] == at || above[at].contains(&own[row]),
            };
            let brief = random.below(2) == 0;
            let answers = world.core.judge(&[2, 3], line, brief, &mut 1_000_000);
            let Ok(answers) = answers else {
                assert!(brief, "{claim}");
                continue;
            };
            for answer in answers {
                if let Verdict::Proven {
                    place,
                    mut cited,
                    partners,
                    ..
                } = answer.verdict
                {
                    proven += 1;
                    cited.extend(partners);
                    assert!(world.entails(place, &cited, rule, &claim), "{claim}");
                }
            }
        }
    }
    assert!(proven > 1000, "{proven}");
}

// Work queued by one line must not land in the next block, which can sit
// at the same depth. Ask at changing places, sometimes with too little
// work to finish, and compare with a judge that never saw those lines.
#[test]
fn a_refused_or_unfinished_line_changes_nothing() {
    let mut random = Random(0x5851_f42d_4c95_7f2d);
    let (mut proven, mut starved) = (0, 0);
    for _ in 0..3000 {
        let seed = random.0;
        let mut world = World::new(&mut random);
        for _ in 0..3 {
            let (claim, rule) = (random.formula(2), random.formula(2));
            let leaf = 2 + random.below(2);
            let mut small = random.below(400);
            let lost = world.ask(leaf, &rule, &claim, &mut small);
            starved += usize::from(lost.is_none());
        }
        let (claim, rule) = (random.formula(2), random.formula(2));
        let leaf = 2 + random.below(2);
        let used = world.ask(leaf, &rule, &claim, &mut 1_000_000).unwrap();
        let mut fresh = World::new(&mut Random(seed));
        let clean = fresh.ask(leaf, &rule, &claim, &mut 1_000_000).unwrap();
        assert_eq!(used, clean, "{claim} by {rule}");
        proven += usize::from(used.is_some());
    }
    assert!(proven > 100 && starved > 1000, "{proven} {starved}");
}

// What is posted before a question is paid for as it is written, whoever
// asks. Else a small allowance would not stop a large input.
#[test]
fn large_premises_need_a_large_allowance() {
    let mut random = Random(0x2545_f491_4f6c_dd1d);
    let premises: Vec<_> = (0..4000).map(|_| random.formula(3)).collect();
    let premises: Vec<_> = premises.iter().collect();
    let forms = Rc::new(caffeine_language::forms::Forms::default());
    let claim = atom(0);
    let term = Term {
        name: Symbol::sign("x"),
        args: None,
        short: None,
    };
    let ask = Sizes {
        args: std::slice::from_ref(&term),
        given: std::slice::from_ref(&term),
        kind: &|_| None,
        claim: None,
    };
    let (mut work, mut other) = (1000, 1000);
    assert!(Core::follows(&forms, &premises, &claim, &mut work).is_err());
    assert!(Core::sizes_under(&forms, &premises, &ask, &mut other).is_err());
    // Work that was too much was done, so none of it is given back.
    assert_eq!((work, other), (0, 0));
    let (mut work, mut other) = (1 << 25, 1 << 25);
    assert!(Core::follows(&forms, &premises, &claim, &mut work).is_ok());
    assert!(Core::sizes_under(&forms, &premises, &ask, &mut other).is_ok());
    assert!(work.max(other) < (1 << 25) - 1000);
}

// The caller names a row for each branch. Too few of them, or in another
// order, and nothing leaves the block.
#[test]
fn a_lift_needs_the_rows_of_its_branches_in_order() {
    let (case, other) = (atom(0), F::Not(Box::new(atom(0))));
    let whole = F::Or(vec![case.clone(), other.clone()]);
    let lift = |rows: &[usize]| {
        let mut core = Core::new(&Rc::default());
        core.place((None, None), &[]);
        core.place((Some(0), Some(7)), &[(&case, 0)]);
        core.post(1, &atom(1), 1);
        core.place((Some(0), Some(7)), &[(&other, 2)]);
        core.post(2, &atom(1), 3);
        let shared = Shared {
            formula: atom(1),
            rows: rows.to_vec(),
        };
        let (question, mut work) = ((&whole, None), 100_000);
        let found = core.finish((0, 0, 7), question, &[shared], &|_, _| true, &mut work);
        match found {
            Ok(Finish::Covered(answers)) => answers[0].is_some(),
            _ => panic!("the branches cover everything"),
        }
    };
    assert!(lift(&[1, 3]));
    assert!(!lift(&[3, 1]) && !lift(&[1]) && !lift(&[1, 3, 3]));
}

// Two statements may both say `x = y`, the one about values of a type with one
// value and the other about any. The words are the same and the claims not.
#[test]
fn one_word_at_two_types_is_two_terms() {
    let [one, two] = ["One", "Two"].map(|sort| {
        let input = |name| Term {
            name: Symbol::input(name, &Type::plain(sort)),
            args: None,
            short: None,
        };
        F::Atomic(Atom::Equal(input("x"), input("y")))
    });
    assert_eq!(one.to_string(), two.to_string());
    let follows = |known: &F<'static>, claim: &F<'static>| {
        let forms = Rc::default();
        Core::follows(&forms, &[known], claim, &mut 10_000).unwrap_or(false)
    };
    assert!(follows(&one, &one));
    assert!(!follows(&one, &two));
    let not = |formula: &F<'static>| F::Not(Box::new(formula.clone()));
    assert!(!follows(&F::And(vec![one.clone(), not(&two)]), &F::False));
}
