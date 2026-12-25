//! R-STEPS-28. Consequences between written groups that short definitions
//! alone would miss. Each is at most one clause per side, part or pair of
//! written groups. Alternatives are never multiplied out.
use super::letters::{Letters, Lit, Owner, Shape};
use std::collections::{BTreeMap, BTreeSet};

impl Letters<'_> {
    // Absorption: E and (A or E) is E. Local check: if E is true both sides
    // are true, and if E is false both are false.
    pub(super) fn absorb(&self, set: &mut BTreeSet<Lit>) {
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

    // The alternatives of `!lit` may themselves be groups. One of them
    // also gives the division: A or (B and C) is (A or B) and (A or C).
    // Several give only the parts they share, never their product.
    pub(super) fn divide(&mut self, lit: Lit, group: &[Lit]) {
        let sides: Vec<_> = group
            .iter()
            .filter_map(|&part| Some((part, self.parts_of_group(!part)?)))
            .collect();
        if let [(side, _)] = sides.as_slice() {
            let division = self.division(group, *side);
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

    // `(A and B) implies C` is one flat group. Another row can speak of
    // `A and B` as a whole, so relate every group to the groups inside it.
    pub(super) fn nest(&mut self, lit: Lit, group: &[Lit]) {
        let members: BTreeSet<_> = group.iter().copied().collect();
        let mut pairs = vec![];
        for first in group {
            for &inner in self.by_first.get(first).into_iter().flatten() {
                let parts = self.parts(inner);
                self.work += 1;
                if parts.len() < group.len() && parts.iter().all(|p| members.contains(p)) {
                    pairs.push((lit, inner));
                }
            }
        }
        for &outer in self.containing.get(&group[0]).into_iter().flatten() {
            let Shape::And(parts) = self.shape(outer) else {
                continue;
            };
            if parts.len() > group.len() && group.iter().all(|p| parts.binary_search(p).is_ok()) {
                pairs.push((outer, lit));
            }
        }
        self.by_first.entry(group[0]).or_default().push(lit);
        self.work += self.containing.get(&group[0]).map_or(0, Vec::len);
        for (outer, inner) in pairs {
            let within = self.parts(inner);
            let rest = self
                .parts(outer)
                .into_iter()
                .filter(|p| !within.contains(p));
            let lits = [outer, !inner].into_iter().chain(rest.map(|p| !p));
            let lits = lits.collect();
            self.clause(lits, Owner::Letter(outer.letter()));
        }
    }

    /// The conjuncts an implication or an iff can be divided into.
    pub fn divisions(&mut self, lit: Lit) -> Vec<Lit> {
        if let Some(both) = self.directions(lit) {
            return both.to_vec();
        }
        let Shape::And(group) = self.shape(lit).clone() else {
            return vec![];
        };
        let side = |part: &&Lit| self.parts_of_group(!**part).is_some();
        let sides: Vec<_> = group.iter().filter(side).copied().collect();
        match sides.as_slice() {
            [side] if lit.negative() => self.division(&group, *side),
            _ => vec![],
        }
    }

    // A or (B and C) is (A or B) and (A or C).
    fn division(&mut self, group: &[Lit], side: Lit) -> Vec<Lit> {
        let rest: Vec<_> = group.iter().copied().filter(|&p| p != side).collect();
        let parts = self.parts(!side).into_iter();
        parts
            .map(|part| {
                let mut members = rest.clone();
                members.push(!part);
                !self.and(members)
            })
            .collect()
    }
}
