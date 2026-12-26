//! R-STEPS-28. [PlaistedGreenbaum1986] §§1 and 1.1, structure-preserving
//! clause form. Every written sub-formula has one letter and short defining
//! clauses, so nothing is distributed. They need one direction for each
//! polarity. Here a letter is defined in both, so it is equal to its formula.
//! `and`, `or`, `implies` and `not`
//! share one signed group. The defining clauses never carry evidence.
use super::RowId;
use super::equality::Equality;
use super::tested::Tested;
use caffeine_language::forms::Forms;
use caffeine_language::syntax::{Atom, Formula};
use std::collections::{BTreeMap, BTreeSet};
use std::hash::{DefaultHasher, Hash, Hasher};
use std::ops::Not;
use std::rc::Rc;

/// A signed letter: twice the letter, plus one if negated.
#[derive(Default, Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(super) struct Lit(u32);

pub(super) const TRUE: Lit = Lit(0);
pub(super) const FALSE: Lit = Lit(1);

impl Lit {
    pub fn index(self) -> usize {
        self.0 as usize
    }
    pub fn letter(self) -> usize {
        self.index() / 2
    }
    pub fn negative(self) -> bool {
        self.0 & 1 == 1
    }
    pub fn at(index: usize) -> Self {
        Self(u32::try_from(index).expect("bounded source"))
    }
    pub(super) fn signed(self, negate: bool) -> Self {
        if negate { !self } else { self }
    }
}

impl Not for Lit {
    type Output = Self;
    fn not(self) -> Self {
        Self(self.0 ^ 1)
    }
}

#[derive(Clone)]
pub(super) enum Shape {
    Atom,
    And(Vec<Lit>),
    Iff(Lit, Lit),
}

/// A definition belongs to its letter. A row clause holds the suppositions
/// of its place first, then one part of the written result.
#[derive(Clone, Copy, Eq, PartialEq)]
pub(super) enum Owner {
    Letter(usize),
    // True by form of its terms.
    Equality,
    // True of every value of a data type.
    Data,
    Row {
        row: RowId,
        place: usize,
        guards: usize,
    },
}

pub(super) struct Clause {
    pub lits: Vec<Lit>,
    pub owner: Owner,
}

impl Clause {
    pub fn owns(&self, lit: Lit) -> bool {
        self.owner == Owner::Letter(lit.letter())
    }
}

pub(super) struct Letters<'a> {
    pub shapes: Vec<Shape>,
    pub(super) atoms: BTreeMap<Atom<'a>, Lit>,
    // The atoms in order of creation.
    pub(super) names: Vec<Atom<'a>>,
    pub(super) groups: BTreeMap<Vec<Lit>, Lit>,
    pub(super) iffs: BTreeMap<(Lit, Lit), Lit>,
    pub clauses: Vec<Clause>,
    // Clauses that lose a member when this literal is forced.
    pub falsifies: Vec<Vec<usize>>,
    // Groups in order of creation, for matching earlier conditional rows.
    pub written: Vec<Lit>,
    pub containing: BTreeMap<Lit, Vec<Lit>>,
    pub(super) by_first: BTreeMap<Lit, Vec<Lit>>,
    pub work: usize,
    // A number for each letter's form, whatever was written before it.
    pub(super) order: Vec<u64>,
    pub(super) equality: Equality<'a>,
    pub(super) forms: Rc<Forms<'a>>,
    // The values that have been asked for their form.
    pub(super) tested: Tested<'a>,
    // Facts that need no premise. Only data types have them.
    pub(super) units: Vec<usize>,
    // As the question asks for it, see `Core::judge`.
    pub(super) brief: bool,
    // Whether a brief question passed over anything.
    pub(super) hid: std::cell::Cell<bool>,
}

// More letters than any reviewed proof needs. Past it no line is judged.
const LETTERS: usize = 65_536;

impl Default for Letters<'_> {
    fn default() -> Self {
        Self {
            shapes: vec![Shape::And(vec![])],
            atoms: BTreeMap::new(),
            names: vec![],
            groups: BTreeMap::new(),
            iffs: BTreeMap::new(),
            clauses: vec![],
            falsifies: vec![vec![], vec![]],
            written: vec![],
            containing: BTreeMap::new(),
            by_first: BTreeMap::new(),
            work: 0,
            order: vec![0],
            equality: Equality::default(),
            forms: Rc::default(),
            tested: Tested::default(),
            units: vec![],
            brief: false,
            hid: false.into(),
        }
    }
}

impl<'a> Letters<'a> {
    pub fn new(forms: Rc<Forms<'a>>) -> Self {
        Self {
            equality: Equality::new(Rc::clone(&forms)),
            forms,
            ..Self::default()
        }
    }

    pub(super) fn fresh(&mut self, shape: Shape, name: Option<&Atom<'a>>) -> Lit {
        let lit = Lit::at(2 * self.shapes.len());
        let mut form = DefaultHasher::new();
        let mut parts = match &shape {
            Shape::Atom => vec![],
            Shape::And(parts) => parts.iter().map(|&p| self.rank(p)).collect(),
            Shape::Iff(left, right) => vec![(0, false), self.rank(*left), self.rank(*right)],
        };
        parts.sort_unstable();
        (name.map(ToString::to_string), parts).hash(&mut form);
        self.order.push(form.finish());
        self.shapes.push(shape);
        self.falsifies.extend([vec![], vec![]]);
        self.work += 1;
        lit
    }

    /// Sorts letters by their form. Row and letter numbers play no part.
    pub fn rank(&self, lit: Lit) -> (u64, bool) {
        (self.order[lit.letter()], lit.negative())
    }

    pub fn full(&self) -> bool {
        self.shapes.len() > LETTERS
    }

    pub fn shape(&self, lit: Lit) -> &Shape {
        &self.shapes[lit.letter()]
    }

    pub fn clause(&mut self, lits: Vec<Lit>, owner: Owner) {
        let id = self.clauses.len();
        self.work += lits.len();
        if lits.len() == 1 && matches!(owner, Owner::Equality | Owner::Data) {
            self.units.push(id);
        }
        for &lit in &lits {
            self.falsifies[(!lit).index()].push(id);
        }
        self.clauses.push(Clause { lits, owner });
    }

    pub fn formula(&mut self, formula: &Formula<'a>) -> Lit {
        match formula {
            Formula::Atomic(atom) => self.atom(atom),
            Formula::False => FALSE,
            Formula::Not(inner) => !self.formula(inner),
            Formula::And(parts) => {
                let parts = parts.iter().map(|p| self.formula(p)).collect();
                self.and(parts)
            }
            Formula::Or(parts) => {
                let parts = parts.iter().map(|p| self.formula(p)).collect();
                self.or(parts)
            }
            Formula::Implies(head, tail) => {
                let parts = vec![!self.formula(head), self.formula(tail)];
                self.or(parts)
            }
            Formula::Iff(left, right) => {
                let (left, right) = (self.formula(left), self.formula(right));
                self.iff(left, right)
            }
        }
    }

    // `t = t` is true. The sides of an equation have no order.
    pub(super) fn atom(&mut self, atom: &Atom<'a>) -> Lit {
        let turned = match atom {
            // The same letter as the equation that it is short for.
            Atom::Is(value, whole) => {
                return self.atom(&Atom::Equal(value.clone(), whole.clone()));
            }
            Atom::Equal(left, right) if left == right => return TRUE,
            Atom::Equal(left, right) if left > right => {
                Some(Atom::Equal(right.clone(), left.clone()))
            }
            _ => None,
        };
        let atom = turned.as_ref().unwrap_or(atom);
        if let Some(&lit) = self.atoms.get(atom) {
            self.again(lit);
            return lit;
        }
        let lit = self.fresh(Shape::Atom, Some(atom));
        self.atoms.insert(atom.clone(), lit);
        self.names.push(atom.clone());
        self.equality.add(lit, atom);
        if let Atom::Equal(left, right) = atom {
            self.tests_in(lit, |db| db.relate(lit, left, right));
        }
        lit
    }

    pub fn or(&mut self, parts: Vec<Lit>) -> Lit {
        !self.and(parts.into_iter().map(Not::not).collect())
    }

    pub fn and(&mut self, parts: Vec<Lit>) -> Lit {
        self.work += parts.len();
        let mut set = BTreeSet::new();
        for part in parts {
            match self.shape(part) {
                Shape::And(inner) if !part.negative() => set.extend(inner.iter().copied()),
                _ => _ = set.insert(part),
            }
        }
        if set.contains(&FALSE) {
            return FALSE;
        }
        self.absorb(&mut set);
        let group: Vec<_> = set.into_iter().collect();
        match group.as_slice() {
            [] => return TRUE,
            [one] => return *one,
            _ => {}
        }
        if let Some(&lit) = self.groups.get(&group) {
            return lit;
        }
        let lit = self.fresh(Shape::And(group.clone()), None);
        self.groups.insert(group.clone(), lit);
        self.written.push(lit);
        for &part in &group {
            self.containing.entry(part).or_default().push(lit);
        }
        if group
            .iter()
            .any(|part| group.binary_search(&!*part).is_ok())
        {
            self.clause(vec![!lit], Owner::Letter(lit.letter()));
        }
        self.define(lit, &group);
        if !self.full() {
            self.divide(lit, &group);
            self.nest(lit, &group);
            self.tabulate_around(lit);
        }
        lit
    }

    // The whole gives each part, and all the parts give the whole.
    pub(super) fn define(&mut self, lit: Lit, parts: &[Lit]) {
        let owner = Owner::Letter(lit.letter());
        let parts: BTreeSet<_> = parts.iter().copied().collect();
        for &part in &parts {
            self.clause(vec![!lit, part], owner);
        }
        let whole = std::iter::once(lit).chain(parts.iter().map(|&p| !p));
        self.clause(whole.collect(), owner);
    }

    pub(super) fn iff(&mut self, left: Lit, right: Lit) -> Lit {
        let sign = left.negative() != right.negative();
        let (mut left, mut right) = (left.signed(left.negative()), right.signed(right.negative()));
        if left > right {
            std::mem::swap(&mut left, &mut right);
        }
        if left == TRUE {
            return right.signed(sign);
        }
        if let Some(&lit) = self.iffs.get(&(left, right)) {
            return lit.signed(sign);
        }
        let lit = self.fresh(Shape::Iff(left, right), None);
        self.iffs.insert((left, right), lit);
        for whole in [lit, !lit] {
            let parts = self.directions(whole).expect("iff letter");
            self.define(whole, &parts);
        }
        self.associate(lit, left, right);
        self.tabulate(lit);
        lit.signed(sign)
    }

    /// What a letter says, unless it stands for something that is not written.
    pub(super) fn says(&self, lit: Lit) -> Option<Formula<'a>> {
        let whole = match self.shape(lit) {
            Shape::Atom => {
                let plain = lit.signed(lit.negative());
                let atom = self.atoms.iter().find(|atom| *atom.1 == plain)?;
                Formula::Atomic(atom.0.clone())
            }
            Shape::And(parts) if parts.is_empty() => Formula::Not(Box::new(Formula::False)),
            Shape::And(parts) => {
                let parts = parts.iter().map(|&part| self.says(part));
                Formula::And(parts.collect::<Option<_>>()?)
            }
            Shape::Iff(left, right) => {
                Formula::Iff(Box::new(self.says(*left)?), Box::new(self.says(*right)?))
            }
        };
        Some(match lit.negative() {
            true if lit == !TRUE => Formula::False,
            true => Formula::Not(Box::new(whole)),
            false => whole,
        })
    }

    pub(super) fn parts_of_group(&self, lit: Lit) -> Option<Vec<Lit>> {
        match self.shape(lit) {
            Shape::And(parts) if !lit.negative() && !parts.is_empty() => Some(parts.clone()),
            _ => None,
        }
    }

    /// The conjuncts of a claim or a row.
    pub fn parts(&self, lit: Lit) -> Vec<Lit> {
        self.parts_of_group(lit).unwrap_or_else(|| vec![lit])
    }

    /// The alternatives of an `or`.
    pub fn sides(&self, lit: Lit) -> BTreeSet<Lit> {
        match self.shape(lit) {
            Shape::And(parts) if lit.negative() => parts.iter().map(|&p| !p).collect(),
            _ => BTreeSet::from([lit]),
        }
    }

    /// The atoms below a letter.
    pub fn atoms(&self, lit: Lit) -> BTreeSet<usize> {
        let mut atoms = BTreeSet::new();
        let mut todo = vec![lit];
        while let Some(lit) = todo.pop() {
            match self.shape(lit) {
                Shape::Atom => _ = atoms.insert(lit.letter()),
                Shape::And(parts) => todo.extend(parts),
                Shape::Iff(left, right) => todo.extend([left, right]),
            }
        }
        atoms
    }

    /// Both implications of a signed iff.
    pub fn directions(&mut self, lit: Lit) -> Option<[Lit; 2]> {
        let Shape::Iff(left, right) = *self.shape(lit) else {
            return None;
        };
        let right = right.signed(lit.negative());
        Some([self.or(vec![!left, right]), self.or(vec![left, !right])])
    }
}
