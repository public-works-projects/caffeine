//! Claims with choices inside choices, about values of a data type and free
//! predicates. Whatever the judge accepts must be true in every table, and
//! it must accept the same if it leaves out no branch. The order of branches
//! comes from a hash of the text, so each question is asked under many names.
use super::choice::patient;
use super::*;
use caffeine_language::syntax::{Atom, Formula as F, Term};
use caffeine_language::types::{Symbol, Type};

struct Random(u64);

impl Random {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        usize::try_from(self.0 >> 33).unwrap() % n
    }
}

const WORDS: [&str; 24] = [
    "Yes", "Nay", "p0", "a", "B", "Cc", "d", "Zero", "q", "M", "n7", "Tt", "x", "Ya", "w", "Of",
    "Up", "k", "Low", "r2", "One", "z", "Ab", "h",
];

/// Names for three forms, two inputs and three predicates.
struct Named {
    names: [&'static str; 8],
    forms: Rc<Forms<'static>>,
}

/// A formula without names.
#[derive(Clone)]
enum Plain {
    /// An input is this form.
    Is(usize, usize),
    /// The two inputs are equal.
    Same,
    /// `Q(v)` for an input v.
    Holds(usize),
    Free(usize),
    Not(Box<Self>),
    Two(usize, Box<Self>, Box<Self>),
}
use Plain::{Free, Holds, Is, Not, Same, Two};

// The values of the inputs, what Q says of each value, and the two others.
type Row = ([usize; 2], usize, usize);

impl Plain {
    fn two(join: usize, one: Self, other: Self) -> Self {
        Two(join, Box::new(one), Box::new(other))
    }

    fn signed(self, yes: bool) -> Self {
        if yes { self } else { Not(Box::new(self)) }
    }

    fn random(random: &mut Random, size: usize, depth: usize) -> Self {
        if depth > 0 && random.below(6) > 0 {
            let inner = |random: &mut Random| Self::random(random, size, depth - 1);
            let (one, other) = (inner(random), inner(random));
            let join = random.below(4);
            return Self::two(join, one, other).signed(random.below(5) > 0);
        }
        let plain = match random.below(8) {
            0..=2 => Is(random.below(2), random.below(size)),
            3 => Same,
            4 | 5 => Holds(random.below(2)),
            _ => Free(random.below(2)),
        };
        plain.signed(random.below(3) > 0)
    }

    fn truth(&self, row: Row) -> bool {
        match self {
            Is(input, form) => row.0[*input] == *form,
            Same => row.0[0] == row.0[1],
            Holds(input) => row.1 >> row.0[*input] & 1 == 1,
            Free(at) => row.2 >> at & 1 == 1,
            Not(inner) => !inner.truth(row),
            Two(join, one, other) => {
                let (one, other) = (one.truth(row), other.truth(row));
                match join {
                    0 => one && other,
                    1 => one || other,
                    2 => !one || other,
                    _ => one == other,
                }
            }
        }
    }
}

impl Named {
    fn new(names: [&'static str; 8], size: usize) -> Self {
        let mut forms = Forms::default();
        forms.declare("T");
        for name in &names[..size] {
            forms.add(name, "T", vec![]);
        }
        let forms = Rc::new(forms);
        Self { names, forms }
    }

    fn random(random: &mut Random, size: usize) -> Self {
        let mut words = WORDS.to_vec();
        let names = std::array::from_fn(|_| words.swap_remove(random.below(words.len())));
        Self::new(names, size)
    }

    fn put(&self, plain: &Plain) -> F<'static> {
        let kind = Type::plain("T");
        let input = |at: usize| Term {
            name: Symbol::input(self.names[3 + at], &kind),
            args: None,
            short: None,
        };
        let holds = |name, args| F::Atomic(Atom::Predicate(Term::call(Symbol::plain(name), args)));
        match plain {
            Is(at, form) => {
                let form = Term::call(Symbol::plain(self.names[*form]), vec![]);
                F::Atomic(Atom::Equal(input(*at), form))
            }
            Same => F::Atomic(Atom::Equal(input(0), input(1))),
            Holds(at) => holds(self.names[5], vec![input(*at)]),
            Free(at) => holds(self.names[6 + at], vec![]),
            Not(inner) => F::Not(Box::new(self.put(inner))),
            Two(join, one, other) => {
                let (one, other) = (self.put(one), self.put(other));
                match join {
                    0 => F::And(vec![one, other]),
                    1 => F::Or(vec![one, other]),
                    2 => F::Implies(Box::new(one), Box::new(other)),
                    _ => F::Iff(Box::new(one), Box::new(other)),
                }
            }
        }
    }

    fn follows(&self, known: &[Plain], claim: &Plain) -> Option<bool> {
        let known: Vec<_> = known.iter().map(|one| self.put(one)).collect();
        let known: Vec<_> = known.iter().collect();
        Core::follows(&self.forms, &known, &self.put(claim), &mut 1_000_000).ok()
    }
}

fn entails(size: usize, known: &[Plain], claim: &Plain) -> bool {
    let rows = (0..size * size * (1 << size) * 4).map(|row| {
        let (inputs, rest) = (row % (size * size), row / (size * size));
        ([inputs % size, inputs / size], rest / 4, rest % 4)
    });
    let mut rows = rows.filter(|row| known.iter().all(|one| one.truth(*row)));
    rows.all(|row| claim.truth(row))
}

// Every claim `F implies Z` where F joins three of these, or their denials.
#[test]
fn small_claims_are_true_in_every_table() {
    let atoms = [Is(0, 0), Is(0, 1), Holds(0), Free(0)];
    let mut leaves: Vec<_> = atoms.to_vec();
    leaves.extend(atoms.map(|atom| atom.signed(false)));
    let mut random = Random(0x9e37_79b9_7f4a_7c15);
    let mut names: Vec<_> = (0..12).map(|_| Named::random(&mut random, 2)).collect();
    // The two forms and the input in each order.
    for [one, other, input] in [
        ["A", "B", "C"],
        ["A", "C", "B"],
        ["B", "A", "C"],
        ["B", "C", "A"],
        ["C", "A", "B"],
        ["C", "B", "A"],
    ] {
        names.push(Named::new([one, other, "D", input, "E", "Q", "Z", "Y"], 2));
    }
    let mut proven = 0;
    for at in 0..4 * 4 * 8 * 8 * 8 {
        let digit = |place: usize, base: usize| at / place % base;
        let [a, b, c] = [16, 128, 1024].map(|place| leaves[digit(place, 8)].clone());
        let inner = Plain::two(digit(1, 4), a, b);
        let claim = Plain::two(2, Plain::two(digit(4, 4), inner, c), Free(1));
        let real = entails(2, &[], &claim);
        // All of them for the claims that are false, since those can go wrong.
        let own = if real { &names[..1] } else { &names[at % 3..] };
        for names in own.iter().step_by(3) {
            let found = names.follows(&[], &claim);
            assert!(found != Some(true) || real, "{}", names.put(&claim));
            proven += usize::from(found == Some(true));
        }
    }
    assert!(proven > 300, "{proven}");
}

#[test]
fn no_branch_is_left_out_that_was_needed() {
    let mut random = Random(0x5851_f42d_4c95_7f2d);
    let mut proven = 0;
    for _ in 0..12_000 {
        let size = 2 + random.below(2);
        let rows = random.below(4);
        let known: Vec<_> = (0..rows)
            .map(|_| Plain::random(&mut random, size, 1))
            .collect();
        let claim = Plain::random(&mut random, size, 4);
        let real = entails(size, &known, &claim);
        for _ in 0..3 {
            let names = Named::random(&mut random, size);
            let found = names.follows(&known, &claim);
            let patient = patient::with(|| names.follows(&known, &claim));
            let text = || {
                let known: Vec<_> = known.iter().map(|one| names.put(one).to_string()).collect();
                format!("{} from {known:?}", names.put(&claim))
            };
            assert!(found != Some(true) || real, "{}", text());
            assert!(patient != Some(true) || real, "{}", text());
            if let (Some(found), Some(patient)) = (found, patient) {
                assert_eq!(found, patient, "{}", text());
            }
            proven += usize::from(found == Some(true));
        }
    }
    assert!(proven > 1000, "{proven}");
}

// The same for a line with its reason, which leaves a mark. What it names is
// all that it needs.
#[test]
fn a_reason_leaves_out_no_branch_either() {
    let mut random = Random(0x2545_f491_4f6c_dd1d);
    let mut proven = 0;
    for _ in 0..12_000 {
        let size = 2 + random.below(2);
        let count = 1 + random.below(4);
        let rows: Vec<_> = (0..count)
            .map(|_| Plain::random(&mut random, size, 1))
            .collect();
        let claim = Plain::random(&mut random, size, 4);
        let rule = match random.below(2) {
            0 => Some(Plain::random(&mut random, size, 2)),
            _ => None,
        };
        let names = Named::random(&mut random, size);
        let (says, wants) = (rule.as_ref().unwrap_or(&rows[0]), names.put(&claim));
        let says = names.put(says);
        let judge = || {
            let mut core = Core::new(&names.forms);
            core.place((None, None), &[]);
            for (at, row) in rows.iter().enumerate() {
                core.post(0, &names.put(row), at);
            }
            let line = Line {
                claim: &wants,
                reason: match rule {
                    Some(_) => Reason::Rule(&says),
                    None => Reason::Local(&says),
                },
                floor: 0,
                usable: &|_, _| true,
            };
            let answers = core.judge(&[0], line, false, &mut 1_000_000).ok()?;
            Some(answers.into_iter().next().expect("one leaf").verdict)
        };
        let (found, patient) = (judge(), patient::with(judge));
        for verdict in [&found, &patient].into_iter().flatten() {
            let Verdict::Proven {
                cited, partners, ..
            } = verdict
            else {
                continue;
            };
            proven += 1;
            let used = cited.iter().chain(partners).map(|&row| rows[row].clone());
            let used: Vec<_> = used.chain(rule.clone()).collect();
            assert!(entails(size, &used, &claim), "{wants} by {says}");
        }
        if let (Some(found), Some(patient)) = (found, patient) {
            let holds = |verdict: &Verdict| {
                matches!(verdict, Verdict::Proven { .. } | Verdict::Idle { .. })
            };
            assert_eq!(holds(&found), holds(&patient), "{wants} by {says}");
        }
    }
    assert!(proven > 1000, "{proven}");
}

// The example of a reviewer: only rows make the inner branches fail.
#[test]
fn a_group_inside_a_branch_needs_that_branch() {
    let free = |name: &'static str| {
        let term = Term::call(Symbol::plain(name), vec![]);
        F::Atomic(Atom::Predicate(term))
    };
    let not = |formula: F<'static>| F::Not(Box::new(formula));
    let gives = |one: &F<'static>, other| F::Implies(Box::new(one.clone()), Box::new(other));
    for at in 0..WORDS.len() {
        let name = |more: usize| free(WORDS[(at + more * 5) % WORDS.len()]);
        let [c, d, x, y] = [0, 1, 2, 3].map(name);
        let [e, b, t] = ["ee", "bb", "tt"].map(|end| {
            let name = format!("{end}{at}");
            free(String::leak(name))
        });
        let rows = [
            gives(&c, x.clone()),
            gives(&c, not(x)),
            gives(&d, y.clone()),
            gives(&d, not(y)),
        ];
        let rows: Vec<_> = rows.iter().collect();
        let inner = F::And(vec![F::Or(vec![c, d]), e]);
        let whole = F::And(vec![F::Or(vec![inner.clone(), b]), t.clone()]);
        let forms = Rc::default();
        let follows = |claim: &F<'static>| {
            Core::follows(&forms, &rows, claim, &mut 1_000_000).expect("little work")
        };
        assert!(!follows(&not(whole)), "{at}");
        assert!(follows(&not(F::And(vec![inner, t]))), "{at}");
    }
}
