use super::*;
use crate::syntax::{Atom, Formula as F, Term};
use crate::wide;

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
        name: NAMES[id],
        args: Some(vec![]),
    }))
}

fn truth(f: &F, row: usize) -> bool {
    match f {
        F::Atomic(Atom::Predicate(term)) => {
            row >> NAMES.iter().position(|n| *n == term.name).unwrap() & 1 == 1
        }
        F::Atomic(Atom::Equal(..)) => unreachable!(),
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
                world.core.place(None, &[]);
                continue;
            }
            let f = random.formula(1);
            world.core.place(parent, &[(&f, world.rows.len())]);
            world.rows.push((place, f));
        }
        for _ in 0..2 + random.below(4) {
            let (place, f) = (random.below(4), random.formula(2));
            world.core.post(place, &f, world.rows.len());
            world.rows.push((place, f));
        }
        world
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
            let answers = world.core.judge(&[2, 3], line, &mut 1_000_000).unwrap();
            for answer in answers {
                if let Verdict::Proven {
                    place,
                    mut cited,
                    partners,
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

// The earlier judge distributes clauses. On one flat context it is an
// independent account of the same question.
#[test]
fn the_earlier_judge_agrees_except_on_idle_citations() {
    let mut random = Random(0x2545_f491_4f6c_dd1d);
    let mut lost = vec![];
    let (mut agreed, mut idle) = (0, 0);
    for _ in 0..4000 {
        let rows: Vec<_> = (0..1 + random.below(4))
            .map(|_| random.formula(2))
            .collect();
        let claim = random.formula(2);
        let reason = rows[random.below(rows.len())].clone();
        let mut core = Core::default();
        core.place(None, &[]);
        for (id, row) in rows.iter().enumerate() {
            core.post(0, row, id);
        }
        let line = Line {
            claim: &claim,
            reason: Reason::Local(&reason),
            floor: 0,
            usable: &|_, _| true,
        };
        let new = core
            .judge(&[0], line, &mut 1_000_000)
            .unwrap()
            .remove(0)
            .verdict;
        let refs: Vec<_> = rows.iter().collect();
        let ids: Vec<_> = (0..rows.len()).collect();
        let prefixes = std::cell::RefCell::new(wide::Prefixes::default());
        let input = wide::Input {
            prefixes: &prefixes,
            scope: 0,
            ids: &ids,
            rows: &refs,
        };
        let mut budget = wide::Budget::default();
        let old = wide::check(input, &[], &claim, &reason, false, &mut budget);
        let old = old.unwrap().verdict;
        match (&old, &new) {
            (wide::Verdict::Proven { .. }, Verdict::Proven { .. }) => agreed += 1,
            (wide::Verdict::Proven { .. }, Verdict::Idle { .. }) => idle += 1,
            (wide::Verdict::Proven { .. }, _) => {
                let rows: Vec<_> = rows.iter().map(|f| format!("[{f}]")).collect();
                lost.push(format!(
                    "{} |- {claim} by {reason}: {new:?}",
                    rows.join(" ")
                ));
            }
            _ => {}
        }
    }
    assert!(agreed > 300, "{agreed}");
    assert!(idle < 40, "{idle}");
    // `(A iff C) iff (C and D)`: only distribution merges the two copies of C.
    assert!(lost.len() <= 1, "{lost:#?}");
}
