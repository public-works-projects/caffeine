//! What is accepted holds for all values that are tried here, and what the
//! rules are meant for is accepted.
use caffeine_language::syntax::{Atom, Formula, Term};
use caffeine_language::types::{Symbol, Type};
use caffeine_numbers::Work;
use caffeine_numbers::int::Int;
use caffeine_numbers::plan::{How, Planner, Trouble};
use caffeine_numbers::poly::{Atoms, Poly};
use caffeine_numbers::truth::{Way, prove};

const NAMES: [&str; 3] = ["x", "y", "z"];
const NUMERALS: [&str; 5] = ["0", "1", "2", "3", "7"];
const SIGNS: [&str; 5] = ["=", "<=", "<", ">=", ">"];

fn name(name: &str) -> Term<'_> {
    Term {
        name: Symbol::input(name, &Type::whole()),
        args: None,
        short: None,
    }
}

fn number(digits: &str) -> Term<'_> {
    Term::call(Symbol::numeral(digits), vec![])
}

fn two<'a>(sign: &'static str, left: Term<'a>, right: Term<'a>) -> Term<'a> {
    Term::call(Symbol::sign(sign), vec![left, right])
}

fn compare<'a>(sign: &'static str, left: Term<'a>, right: Term<'a>) -> Formula<'a> {
    Formula::Atomic(match sign {
        "=" => Atom::Equal(left, right),
        _ => Atom::Predicate(two(sign, left, right)),
    })
}

fn not(inner: Formula<'_>) -> Formula<'_> {
    Formula::Not(Box::new(inner))
}

fn accepts(how: &How, facts: &[Formula], claim: &Formula) -> bool {
    let mut planner = Planner {
        how,
        facts,
        claim,
        atoms: Atoms::default(),
        trouble: Trouble::default(),
    };
    let mut work = Work(200_000);
    let find = |question: &_, atoms: &mut _, work: &mut _| planner.find(question, atoms, work);
    prove(
        facts,
        claim,
        &|_| true,
        &mut Atoms::default(),
        &mut work,
        find,
    )
    .is_ok()
}

struct Random(u64);

impl Random {
    fn below(&mut self, end: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % end as u64) as usize
    }

    fn term(&mut self, depth: usize) -> Term<'static> {
        match self.below(if depth == 0 { 2 } else { 5 }) {
            0 => name(NAMES[self.below(3)]),
            1 => number(NUMERALS[self.below(5)]),
            at => two(
                ["+", "-", "*"][at - 2],
                self.term(depth - 1),
                self.term(depth - 1),
            ),
        }
    }

    fn formula(&mut self) -> Formula<'static> {
        let sign = SIGNS[self.below(5)];
        let formula = compare(sign, self.term(2), self.term(2));
        if self.below(5) == 0 {
            not(formula)
        } else {
            formula
        }
    }

    fn how(&mut self) -> How<'static> {
        match self.below(5) {
            0 => How::Multiply(None),
            1 => How::Multiply(Some(self.term(1))),
            2 => How::Divide(self.term(1)),
            3 => How::Square(self.term(1)),
            _ => How::Add,
        }
    }

    fn poly(&mut self, atoms: &mut Atoms<'static>) -> Poly {
        let term = self.term(2);
        atoms.poly(&term, &mut Work(10_000)).expect("small")
    }

    fn way(&mut self, depth: usize, atoms: &mut Atoms<'static>) -> Way {
        let (one, other) = (self.below(4), self.below(4));
        let pick = if depth == 0 { 6 } else { self.below(7) };
        let mut then = || Box::new(self.way(depth.saturating_sub(1), atoms));
        match pick {
            0 => Way::Split(one, Box::new([*then(), *then()])),
            1 => Way::Times(one, other, then()),
            2 => Way::Less(one, other, then()),
            3 => {
                let ways = [*then(), *then()];
                Way::First(self.poly(atoms), Box::new(ways))
            }
            4 => {
                let then = then();
                Way::Scale(one, self.poly(atoms), then)
            }
            5 => {
                let then = then();
                Way::Square(self.poly(atoms), then)
            }
            _ => {
                let times = |random: &mut Self| Int::from(random.below(6) as i64 - 2);
                Way::Sum((0..1 + one).map(|_| (self.below(5), times(self))).collect())
            }
        }
    }
}

fn value(term: &Term, at: [i64; 3]) -> i64 {
    match term.args.as_deref() {
        None => {
            at[NAMES
                .iter()
                .position(|name| *name == term.name.text())
                .unwrap()]
        }
        Some([left, right]) => {
            let (left, right) = (value(left, at), value(right, at));
            match term.name.text() {
                "+" => left + right,
                "-" => left - right,
                _ => left * right,
            }
        }
        Some(_) => term.name.text().parse().unwrap(),
    }
}

fn holds(formula: &Formula, at: [i64; 3]) -> bool {
    match formula {
        Formula::Not(inner) => !holds(inner, at),
        Formula::Atomic(Atom::Equal(left, right)) => value(left, at) == value(right, at),
        Formula::Atomic(Atom::Predicate(term)) => {
            let args = term.args.as_deref().unwrap();
            let (left, right) = (value(&args[0], at), value(&args[1], at));
            match term.name.text() {
                "<=" => left <= right,
                "<" => left < right,
                ">=" => left >= right,
                _ => left > right,
            }
        }
        _ => unreachable!("not made here"),
    }
}

fn never_wrong(facts: &[Formula], claim: &Formula) {
    for at in 0..11 * 11 * 11 {
        let at = [at % 11 - 5, at / 11 % 11 - 5, at / 121 - 5];
        let wrong = facts.iter().all(|fact| holds(fact, at)) && !holds(claim, at);
        assert!(!wrong, "accepted, but wrong at {at:?}");
    }
}

#[test]
fn nothing_wrong_is_accepted() {
    let (mut random, mut accepted) = (Random(0x2545_f491_4f6c_dd1d), 0);
    for _ in 0..60_000 {
        let facts: Vec<_> = (0..1 + random.below(3)).map(|_| random.formula()).collect();
        let (how, claim) = (random.how(), random.formula());
        if accepts(&how, &facts, &claim) {
            accepted += 1;
            never_wrong(&facts, &claim);
        }
    }
    assert!(accepted > 1000, "{accepted}");
}

// The planner is not believed: here chance takes its place.
#[test]
fn no_invented_way_is_believed() {
    let (mut random, mut accepted) = (Random(0x9e37_79b9_7f4a_7c15), 0);
    for _ in 0..400_000 {
        let facts: Vec<_> = (0..random.below(3)).map(|_| random.formula()).collect();
        let claim = random.formula();
        let find = |_: &_, atoms: &mut _, _: &mut _| Ok(Some(random.way(2, atoms)));
        let mut work = Work(100_000);
        let atoms = &mut Atoms::default();
        if prove(&facts, &claim, &|_| true, atoms, &mut work, find).is_ok() {
            accepted += 1;
            never_wrong(&facts, &claim);
        }
    }
    assert!(accepted > 400, "{accepted}");
}

#[test]
fn what_the_rules_are_for() {
    let (x, y, z) = (|| name("x"), || name("y"), || name("z"));
    let times = |left, right| two("*", left, right);
    let five = || number("5");
    // `n*n > 5*n by n > 5`, and not `>=` turned round.
    let above = [compare(">", x(), five())];
    let square = |sign| compare(sign, times(x(), x()), times(five(), x()));
    assert!(accepts(&How::Add, &above, &square(">")));
    assert!(!accepts(&How::Add, &above, &square("<")));
    // `x*z <= y*z` needs the sign of z.
    let below = compare("<=", x(), y());
    let claim = compare("<=", times(x(), z()), times(y(), z()));
    let sign = compare(">=", z(), number("0"));
    assert!(accepts(&How::Add, &[below.clone(), sign], &claim));
    assert!(!accepts(&How::Add, &[below], &claim));
    // `3*x <= 7` gives `x <= 2` by dividing alone.
    let seven = [compare("<=", times(number("3"), x()), number("7"))];
    let two = compare("<=", x(), number("2"));
    assert!(accepts(&How::Divide(number("3")), &seven, &two));
    let one = compare("<=", x(), number("1"));
    assert!(!accepts(&How::Divide(number("3")), &seven, &one));
}

#[test]
fn too_much_is_refused() {
    let long = "9".repeat(20_000);
    let term = Term::call(Symbol::sign("*"), vec![number(&long), number(&long)]);
    let claim = compare("=", term.clone(), term);
    assert!(!accepts(&How::Add, &[], &claim));
}
