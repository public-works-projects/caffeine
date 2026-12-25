//! One signed number for all spellings of a formula that the checker reads
//! alike, with the opposite number for its denial. `1` is true by form.
use super::form::{F, FALSE, Forms, Node, TRUE};
use std::cell::RefCell;
use std::collections::BTreeMap;

pub(super) type Key = i32;

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Shape {
    Atom(F),
    All(Vec<Key>),
    Iff(Key, Key),
}

#[derive(Default)]
pub(super) struct Keys {
    known: RefCell<BTreeMap<F, Key>>,
    fixed: RefCell<BTreeMap<F, Option<bool>>>,
    shapes: RefCell<BTreeMap<Shape, Key>>,
    members: RefCell<BTreeMap<Key, Vec<Key>>>,
}

/// More atoms than this and a formula is not tested for being true by form.
const FORM_ATOMS: usize = 6;
const TABLE_ATOMS: usize = 14;

impl Keys {
    fn number(&self, shape: Shape) -> Key {
        let mut shapes = self.shapes.borrow_mut();
        let next = shapes.len() as Key + 2;
        *shapes.entry(shape).or_insert(next)
    }

    fn all(&self, keys: impl Iterator<Item = Key>) -> Key {
        let mut flat = vec![];
        for key in keys {
            match self.members.borrow().get(&key) {
                Some(inner) => flat.extend(inner),
                None if key == TRUTH => {}
                None => flat.push(key),
            }
        }
        flat.sort_unstable();
        flat.dedup();
        match flat[..] {
            [] => TRUTH,
            [one] => one,
            _ if flat.contains(&-TRUTH) => -TRUTH,
            _ => {
                let key = self.number(Shape::All(flat.clone()));
                self.members.borrow_mut().insert(key, flat);
                key
            }
        }
    }
}

const TRUTH: Key = 1;

impl Forms<'_> {
    pub fn key(&self, f: F) -> Key {
        if let Some(&key) = self.keys.known.borrow().get(&f) {
            return key;
        }
        let key = match self.fixed(f) {
            Some(true) => TRUTH,
            Some(false) => -TRUTH,
            None => self.shape(f),
        };
        self.keys.known.borrow_mut().insert(f, key);
        key
    }

    pub fn same(&self, f: F, g: F) -> bool {
        self.key(f) == self.key(g)
    }

    fn shape(&self, f: F) -> Key {
        let keys = &self.keys;
        match self.node(f) {
            Node::True => TRUTH,
            Node::Atom(..) => keys.number(Shape::Atom(f)),
            Node::Equal(s, t) => keys.number(Shape::Atom(self.equal(s.min(t), s.max(t)))),
            Node::Not(f) => -self.key(f),
            Node::And(fs) => keys.all(fs.iter().map(|&f| self.key(f))),
            Node::Or(fs) => -keys.all(fs.iter().map(|&f| -self.key(f))),
            Node::Implies(a, b) => -keys.all([self.key(a), -self.key(b)].into_iter()),
            Node::Iff(a, b) => {
                let (a, b) = (self.key(a), self.key(b));
                let sign = a.signum() * b.signum();
                let (a, b) = (a.abs().min(b.abs()), a.abs().max(b.abs()));
                match a {
                    TRUTH => sign * b,
                    _ => sign * keys.number(Shape::Iff(a, b)),
                }
            }
        }
    }

    fn holds(&self, f: F, atoms: &[F], row: u32) -> bool {
        let at = |f| self.holds(f, atoms, row);
        match self.node(f) {
            Node::True => true,
            Node::Atom(..) | Node::Equal(..) => {
                let bit = atoms.iter().position(|&a| a == f).unwrap();
                row >> bit & 1 == 1
            }
            Node::Not(f) => !at(f),
            Node::And(fs) => fs.iter().all(|&f| at(f)),
            Node::Or(fs) => fs.iter().any(|&f| at(f)),
            Node::Implies(a, b) => !at(a) || at(b),
            Node::Iff(a, b) => at(a) == at(b),
        }
    }

    /// Whether the formula is true, or false, by its form alone.
    pub fn fixed(&self, f: F) -> Option<bool> {
        if f == TRUE || f == FALSE {
            return Some(f == TRUE);
        }
        if let Some(&known) = self.keys.fixed.borrow().get(&f) {
            return known;
        }
        let atoms = self.atoms(f);
        let (mut same, mut apart) = (0, 0);
        for (i, &atom) in atoms.iter().enumerate() {
            let bit = 1 << (i as u32 % 32);
            match self.sides(atom) {
                Some((s, t)) if s == t => same |= bit,
                Some((s, t)) if self.other_forms(s, t) => apart |= bit,
                _ => {}
            }
        }
        let value = if atoms.len() > FORM_ATOMS {
            None
        } else {
            let rows = (0..1u32 << atoms.len()).filter(|row| row & (same | apart) == same);
            let mut values = rows.map(|row| self.holds(f, &atoms, row));
            let first = values.next();
            values.all(|v| Some(v) == first).then_some(first).flatten()
        };
        self.keys.fixed.borrow_mut().insert(f, value);
        value
    }

    /// What holds where all of `from` do and f does not, with as little
    /// true as can be. None if there is no such place, or too much to look.
    pub fn counter(&self, from: &[F], f: F) -> Option<Vec<F>> {
        let mut atoms = self.atoms(f);
        for atom in from.iter().flat_map(|&g| self.atoms(g)) {
            if !atoms.contains(&atom) {
                atoms.push(atom);
            }
        }
        let fails = |&row: &u32| {
            !self.holds(f, &atoms, row) && from.iter().all(|&g| self.holds(g, &atoms, row))
        };
        let rows = (atoms.len() <= TABLE_ATOMS).then(|| 0..1u32 << atoms.len())?;
        let row = rows.filter(fails).min_by_key(|row| row.count_ones())?;
        let there = atoms.iter().enumerate().filter(|(i, _)| row >> i & 1 == 1);
        Some(there.map(|(_, &atom)| atom).collect())
    }

    /// By truth table over the atoms, with nothing known of equality.
    pub fn follows(&self, from: &[F], f: F) -> bool {
        let mut atoms = self.atoms(f);
        for &g in from {
            for atom in self.atoms(g) {
                if !atoms.contains(&atom) {
                    atoms.push(atom);
                }
            }
        }
        atoms.len() <= TABLE_ATOMS
            && (0..1u32 << atoms.len()).all(|row| {
                self.holds(f, &atoms, row) || !from.iter().all(|&g| self.holds(g, &atoms, row))
            })
    }
}
