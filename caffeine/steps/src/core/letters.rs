//! R-STEPS-28. [PlaistedGreenbaum1986] §2, structure-preserving clause
//! form. Every written sub-formula has one letter and short defining
//! clauses, so nothing is distributed. `and`, `or`, `implies` and `not`
//! share one signed group. The defining clauses never carry evidence.
use super::RowId;
use crate::syntax::{Atom, Formula};
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Not;

/// A signed letter: twice the letter, plus one if negated.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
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
    fn signed(self, negate: bool) -> Self {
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
    has_iff: Vec<bool>,
    atoms: BTreeMap<Atom<'a>, Lit>,
    groups: BTreeMap<Vec<Lit>, Lit>,
    iffs: BTreeMap<(Lit, Lit), Lit>,
    pub clauses: Vec<Clause>,
    // Clauses that lose a member when this literal is forced.
    pub falsifies: Vec<Vec<usize>>,
    // Groups in order of creation, for matching earlier conditional rows.
    pub written: Vec<Lit>,
    pub containing: BTreeMap<Lit, Vec<Lit>>,
    pub work: usize,
}

impl Default for Letters<'_> {
    fn default() -> Self {
        Self {
            shapes: vec![Shape::And(vec![])],
            has_iff: vec![false],
            atoms: BTreeMap::new(),
            groups: BTreeMap::new(),
            iffs: BTreeMap::new(),
            clauses: vec![],
            falsifies: vec![vec![], vec![]],
            written: vec![],
            containing: BTreeMap::new(),
            work: 0,
        }
    }
}

impl<'a> Letters<'a> {
    fn fresh(&mut self, shape: Shape) -> Lit {
        let lit = Lit::at(2 * self.shapes.len());
        let has_iff = match &shape {
            Shape::Atom => false,
            Shape::Iff(..) => true,
            Shape::And(parts) => parts.iter().any(|p| self.has_iff[p.letter()]),
        };
        self.shapes.push(shape);
        self.has_iff.push(has_iff);
        self.falsifies.extend([vec![], vec![]]);
        self.work += 1;
        lit
    }

    pub fn shape(&self, lit: Lit) -> &Shape {
        &self.shapes[lit.letter()]
    }

    pub fn has_iff(&self, lit: Lit) -> bool {
        self.has_iff[lit.letter()]
    }

    pub fn clause(&mut self, lits: Vec<Lit>, owner: Owner) {
        let id = self.clauses.len();
        self.work += lits.len();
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

    fn atom(&mut self, atom: &Atom<'a>) -> Lit {
        if let Some(&lit) = self.atoms.get(atom) {
            return lit;
        }
        let lit = self.fresh(Shape::Atom);
        self.atoms.insert(atom.clone(), lit);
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
        let lit = self.fresh(Shape::And(group.clone()));
        self.groups.insert(group.clone(), lit);
        self.written.push(lit);
        for &part in &group {
            self.containing.entry(part).or_default().push(lit);
        }
        self.define(lit, &group);
        self.divide(lit, &group);
        lit
    }

    // [Tinelli2022Propositional], absorption: E and (A or E) is E.
    fn absorb(&self, set: &mut BTreeSet<Lit>) {
        let idle = set
            .iter()
            .copied()
            .filter(|&part| {
                part.negative()
                    && matches!(self.shape(part), Shape::And(inner)
                        if inner.iter().any(|&member| set.contains(&!member)))
            })
            .collect::<Vec<_>>();
        for part in idle {
            set.remove(&part);
        }
    }

    // The whole gives each part, and all the parts give the whole.
    fn define(&mut self, lit: Lit, parts: &[Lit]) {
        let owner = Owner::Letter(lit.letter());
        let parts: BTreeSet<_> = parts.iter().copied().collect();
        for &part in &parts {
            self.clause(vec![!lit, part], owner);
        }
        let whole = std::iter::once(lit).chain(parts.iter().map(|&p| !p));
        self.clause(whole.collect(), owner);
    }

    // The alternatives of `!lit` may themselves be groups. One of them
    // also gives the division: A or (B and C) is (A or B) and (A or C).
    // Several give only the parts they share, never their product.
    fn divide(&mut self, lit: Lit, group: &[Lit]) {
        let sides: Vec<_> = group
            .iter()
            .filter_map(|&part| Some((part, self.parts_of_group(!part)?)))
            .collect();
        if let [(side, parts)] = sides.as_slice() {
            let rest: Vec<_> = group.iter().copied().filter(|p| p != side).collect();
            let division: Vec<_> = parts
                .iter()
                .map(|&part| {
                    let mut members = rest.clone();
                    members.push(!part);
                    !self.and(members)
                })
                .collect();
            self.define(!lit, &division);
            return;
        }
        let mut shared = BTreeMap::<Lit, Vec<Lit>>::new();
        for (side, parts) in &sides {
            for &part in parts {
                shared.entry(part).or_default().push(*side);
            }
        }
        for (part, holders) in shared.into_iter().filter(|(_, sides)| sides.len() > 1) {
            let rest = group.iter().filter(|p| !holders.contains(p)).map(|&p| !p);
            let lits = [lit, part].into_iter().chain(rest).collect();
            self.clause(lits, Owner::Letter(lit.letter()));
        }
    }

    fn iff(&mut self, left: Lit, right: Lit) -> Lit {
        let sign = left.negative() != right.negative();
        let (mut left, mut right) = (left.signed(left.negative()), right.signed(right.negative()));
        if left > right {
            std::mem::swap(&mut left, &mut right);
        }
        if left == TRUE {
            return right.signed(sign);
        }
        // X iff (X iff Y) is Y. Letters alone would need a case split.
        for (side, whole) in [(left, right), (right, left)] {
            if let Shape::Iff(a, b) = *self.shape(whole)
                && (a == side || b == side)
            {
                return (if a == side { b } else { a }).signed(sign);
            }
        }
        if let Some(&lit) = self.iffs.get(&(left, right)) {
            return lit.signed(sign);
        }
        let lit = self.fresh(Shape::Iff(left, right));
        self.iffs.insert((left, right), lit);
        for whole in [lit, !lit] {
            let parts = self.directions(whole).expect("iff letter");
            self.define(whole, &parts);
        }
        lit.signed(sign)
    }

    fn parts_of_group(&self, lit: Lit) -> Option<Vec<Lit>> {
        match self.shape(lit) {
            Shape::And(parts) if !lit.negative() && !parts.is_empty() => Some(parts.clone()),
            _ => None,
        }
    }

    /// The conjuncts of a claim or a row.
    pub fn parts(&self, lit: Lit) -> Vec<Lit> {
        self.parts_of_group(lit).unwrap_or_else(|| vec![lit])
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
