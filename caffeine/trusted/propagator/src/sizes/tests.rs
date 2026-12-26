//! Random rows about small trees. Whatever is called smaller or the same must
//! be so for all small values, whatever a part of the wrong form gives. The
//! reason alone must be enough for it.
use super::*;
use caffeine_language::types::Type;

#[derive(Clone, Debug, PartialEq)]
enum Tree {
    Leaf,
    One(Box<Tree>),
    Two(Box<Tree>, Box<Tree>),
}
use Tree::{Leaf, One, Two};

fn size(tree: &Tree) -> usize {
    match tree {
        Leaf => 1,
        One(p) => 1 + size(p),
        Two(p, q) => 1 + size(p) + size(q),
    }
}

fn forms() -> Rc<Forms<'static>> {
    let mut forms = Forms::default();
    forms.declare("T");
    for (name, parts) in [
        ("Leaf", vec![]),
        ("One", vec![("p", Type::plain("T"))]),
        (
            "Two",
            vec![("p", Type::plain("T")), ("q", Type::plain("T"))],
        ),
    ] {
        forms.add(name, "T", parts);
    }
    Rc::new(forms)
}

struct Dice(u64);

impl Dice {
    fn roll(&mut self, sides: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        usize::try_from(self.0 >> 20).unwrap() % sides
    }

    fn term(&mut self, depth: usize) -> Term<'static> {
        let name = |name| Term {
            name: Symbol::sign(name),
            args: None,
            short: None,
        };
        if depth == 0 || self.roll(5) < 2 {
            return name(["x", "y", "z"][self.roll(3)]);
        }
        match self.roll(6) {
            0 => Term::call(Symbol::sign("Leaf"), vec![]),
            1 => Term::call(Symbol::sign("One"), vec![self.term(depth - 1)]),
            2 => Term::call(
                Symbol::sign("Two"),
                vec![self.term(depth - 1), self.term(depth - 1)],
            ),
            3 => Term::call(Symbol::sign("f"), vec![self.term(depth - 1)]),
            4 => self.term(depth - 1).part(&Symbol::sign("p")),
            _ => self.term(depth - 1).part(&Symbol::sign("q")),
        }
    }

    fn row(&mut self, forms: &Forms<'static>, depth: usize) -> Formula<'static> {
        if depth > 0 && self.roll(4) == 0 {
            let two = vec![self.row(forms, depth - 1), self.row(forms, depth - 1)];
            return match self.roll(2) {
                0 => Formula::And(two),
                _ => Formula::Or(two),
            };
        }
        let row = match self.roll(2) {
            0 => Formula::Atomic(Atom::Equal(self.term(2), self.term(2))),
            _ => {
                let form = forms.named(["Leaf", "One", "Two"][self.roll(3)]).unwrap();
                Forms::test(form, &self.term(1))
            }
        };
        match self.roll(4) {
            0 => Formula::Not(Box::new(row)),
            _ => row,
        }
    }
}

// Values of the names, and what `f` and the parts give where nothing says.
struct World {
    names: [Tree; 3],
    other: [Tree; 4],
}

impl World {
    fn any(&self, salt: usize, tree: &Tree) -> Tree {
        self.other[(salt + size(tree)) % self.other.len()].clone()
    }

    fn term(&self, term: &Term) -> Tree {
        let args = term.args.iter().flatten();
        let args: Vec<_> = args.map(|arg| self.term(arg)).collect();
        let boxed = |at: usize| Box::new(args[at].clone());
        match term.name.text() {
            "x" => self.names[0].clone(),
            "y" => self.names[1].clone(),
            "z" => self.names[2].clone(),
            "Leaf" => Leaf,
            "One" => One(boxed(0)),
            "Two" => Two(boxed(0), boxed(1)),
            name => match (name, &args[0]) {
                ("p", One(p) | Two(p, _)) => (**p).clone(),
                ("q", Two(_, q)) => (**q).clone(),
                (_, tree) => self.any(name.len() + usize::from(name.as_bytes()[0]), tree),
            },
        }
    }

    fn holds(&self, formula: &Formula) -> bool {
        match formula {
            Formula::Atomic(Atom::Equal(a, b) | Atom::Is(a, b)) => self.term(a) == self.term(b),
            Formula::False => false,
            Formula::Not(inner) => !self.holds(inner),
            Formula::And(parts) => parts.iter().all(|part| self.holds(part)),
            Formula::Or(parts) => parts.iter().any(|part| self.holds(part)),
            _ => unreachable!("not made here"),
        }
    }
}

#[test]
fn smaller_is_smaller_for_every_value() {
    let forms = forms();
    let mut values = vec![Leaf];
    for _ in 0..2 {
        let old = values.clone();
        for a in &old {
            values.push(One(Box::new(a.clone())));
            values.extend(
                old.iter()
                    .map(|b| Two(Box::new(a.clone()), Box::new(b.clone()))),
            );
        }
        values.dedup();
    }
    let name = |name| Term {
        name: Symbol::sign(name),
        args: None,
        short: None,
    };
    let given = [name("x"), name("y")];
    let (mut said, mut met) = (0, 0);
    for seed in 1..5000_u64 {
        let mut dice = Dice(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let rows: Vec<_> = (0..1 + dice.roll(4)).map(|_| dice.row(&forms, 1)).collect();
        let args: Vec<_> = (0..3).map(|_| dice.term(2)).collect();
        let claim = (dice.roll(2) == 0).then(|| dice.row(&forms, 1));
        let ask = Sizes {
            args: &args,
            given: &given,
            kind: &|_| Some(Type::plain("T")),
            claim: claim.as_ref(),
        };
        let known: Vec<_> = rows.iter().collect();
        let table = Core::sizes_under(&forms, &known, &ask, &mut 10_000_000);
        for (arg, row) in args.iter().zip(table.unwrap()) {
            for (old, cell) in given.iter().zip(row) {
                if cell.relation == Relation::Unknown || arg == old {
                    continue;
                }
                said += 1;
                for _ in 0..60 {
                    let mut one = || values[dice.roll(values.len())].clone();
                    let world = World {
                        names: [one(), one(), one()],
                        other: [one(), one(), one(), one()],
                    };
                    let denied = claim.as_ref().is_none_or(|claim| !world.holds(claim));
                    let rows = denied && rows.iter().all(|row| world.holds(row));
                    let because = cell.because.iter().all(|row| world.holds(row));
                    assert!(
                        because || !rows,
                        "{arg} and {old}: the rows do not give the reason"
                    );
                    if because {
                        met += 1;
                        let (new, old) = (world.term(arg), world.term(old));
                        match cell.relation {
                            Relation::Same => assert_eq!(new, old, "{arg}"),
                            _ => assert!(size(&new) < size(&old), "{arg}: {new:?} {old:?}"),
                        }
                    }
                }
            }
        }
    }
    assert!(said > 1000 && met > 10_000, "{said} said, {met} met");
}
