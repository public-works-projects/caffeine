//! The numbered terms and formulas of one proof. Equal things share one
//! number. `or`, `not` and `implies` are signs on an `and`.
use caffeine_language::syntax::{Atom, Formula, Term};
use caffeine_language::types::Symbol;
use std::collections::BTreeMap;

/// The number of a formula, or minus it for its denial.
pub(super) type Lit = i32;
pub(super) type Env<'a> = BTreeMap<&'a str, Lit>;

#[derive(Clone, Eq, PartialEq, Ord, PartialOrd)]
pub(super) enum Thing<'a> {
    Parameter(usize),
    Term(Symbol<'a>, Vec<Lit>),
    Atom(Symbol<'a>, Vec<Lit>),
    Equal(Lit, Lit),
    And(Vec<Lit>),
    Iff(Lit, Lit),
}

#[derive(Default)]
pub(super) struct Things<'a> {
    all: Vec<Thing<'a>>,
    numbers: BTreeMap<Thing<'a>, Lit>,
    /// The entries for things not yet written out.
    pub new: String,
}

impl<'a> Things<'a> {
    pub fn get(&self, lit: Lit) -> &Thing<'a> {
        &self.all[lit.unsigned_abs() as usize - 1]
    }

    fn number(&mut self, thing: Thing<'a>) -> Lit {
        if let Some(&number) = self.numbers.get(&thing) {
            return number;
        }
        let (head, parts) = match &thing {
            Thing::Parameter(_) => ("", vec![]),
            Thing::Term(name, args) | Thing::Atom(name, args) => (name.text(), args.clone()),
            Thing::Equal(left, right) => ("=", vec![*left, *right]),
            Thing::And(parts) => ("and", parts.clone()),
            Thing::Iff(left, right) => ("iff", vec![*left, *right]),
        };
        if !head.is_empty() {
            self.new += &format!("let {head}");
            for part in parts {
                self.new += &format!(" {part}");
            }
            self.new.push('\n');
        }
        self.all.push(thing.clone());
        let number = Lit::try_from(self.all.len()).expect("bounded source");
        self.numbers.insert(thing, number);
        number
    }

    pub fn parameter(&mut self) -> Lit {
        self.number(Thing::Parameter(self.all.len()))
    }

    pub fn and(&mut self, parts: Vec<Lit>) -> Lit {
        self.number(Thing::And(parts))
    }

    pub fn equal(&mut self, left: Lit, right: Lit) -> Lit {
        self.number(Thing::Equal(left, right))
    }

    pub fn term(&mut self, term: &Term<'a>, env: &Env<'a>) -> Lit {
        let Some(args) = &term.args else {
            return env[term.name.text()];
        };
        let args = args.iter().map(|arg| self.term(arg, env)).collect();
        self.number(Thing::Term(term.name.clone(), args))
    }

    pub fn formula(&mut self, formula: &Formula<'a>, env: &Env<'a>) -> Lit {
        match formula {
            Formula::Atomic(Atom::Equal(left, right) | Atom::Is(left, right)) => {
                let (left, right) = (self.term(left, env), self.term(right, env));
                self.equal(left, right)
            }
            Formula::Atomic(Atom::Predicate(atom)) => {
                let args = atom.args.iter().flatten();
                let args = args.map(|arg| self.term(arg, env)).collect();
                self.number(Thing::Atom(atom.name.clone(), args))
            }
            Formula::False => -self.and(vec![]),
            Formula::Not(inner) => -self.formula(inner, env),
            Formula::And(parts) => {
                let parts = parts.iter().map(|part| self.formula(part, env)).collect();
                self.and(parts)
            }
            Formula::Or(parts) => {
                let parts = parts.iter().map(|part| -self.formula(part, env)).collect();
                -self.and(parts)
            }
            Formula::Implies(head, tail) => {
                let parts = vec![self.formula(head, env), -self.formula(tail, env)];
                -self.and(parts)
            }
            Formula::Iff(left, right) => {
                let (left, right) = (self.formula(left, env), self.formula(right, env));
                self.number(Thing::Iff(left, right))
            }
        }
    }
}
