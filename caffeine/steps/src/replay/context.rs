//! R-STEPS-25. [Pfenning2004Hypotheses] §2.3, Theorem 2.1.
//! Exchange, weakening and contraction of reusable hypotheses within
//! one flat proof. Facts are never entries in the assumption index.
use super::*;
use crate::key::Key;

// Keep binders on individual uses until the destination has been
// checked. Two premises can discharge different openings of the same key.
#[derive(Clone)]
pub(crate) struct Witness {
    pub id: usize,
    pub(super) under: Vec<usize>,
}

pub(crate) fn rows(ids: &[usize]) -> Vec<Witness> {
    ids.iter()
        .map(|&id| Witness { id, under: vec![] })
        .collect()
}

pub(crate) fn ids(proof: &[Witness]) -> Vec<usize> {
    proof.iter().map(|w| w.id).collect()
}

pub(super) fn discharge_at(mut proof: Vec<Witness>, a: usize) -> Vec<Witness> {
    if !proof.iter().any(|w| w.id == a) {
        proof.push(Witness {
            id: a,
            under: vec![],
        });
    }
    for w in &mut proof {
        w.under.push(a)
    }
    proof
}

#[derive(Default)]
pub(crate) struct Bindings {
    pub support: Vec<usize>,
    pub changed: Vec<[usize; 2]>,
    pub discharged: Vec<usize>,
}

impl<'a> Proof<'a> {
    // The first opening of a typed key gives its label. Keep each
    // actual occurrence distinct, including repeated openings on a path.
    pub(super) fn label_for(&self, head: &Formula) -> usize {
        let key = Key::of(head);
        self.scopes
            .iter()
            .filter(|s| s.arm.is_none() && s.frame == self.active)
            .filter_map(|s| s.assumption)
            .find(|&a| self.facts[a].key == key)
            .unwrap_or(self.facts.len())
    }

    pub(super) fn label(&self, a: usize) -> usize {
        let s = &self.scopes[self.facts[a].scope];
        if s.arm.is_some() { a } else { s.label }
    }

    pub(super) fn visible(&self, fact: &Fact, scope: usize, work: &mut usize) -> Option<bool> {
        if self.ancestor(fact.scope, scope) {
            return Some(true);
        }
        if !self.ancestor(self.scopes[fact.scope].frame, scope) {
            return Some(false);
        }
        *work = work.checked_sub(fact.support.len())?;
        Some(
            fact.support
                .iter()
                .all(|&a| self.scopes[scope].context.contains_key(&self.label(a))),
        )
    }

    // A binder belongs only to its own subproof. A free requirement
    // must resolve to a destination assumption, never to another input.
    pub(crate) fn bindings(
        &self,
        scope: usize,
        uses: &[Witness],
        work: &mut usize,
    ) -> Option<Bindings> {
        let mut bound = BTreeSet::new();
        let mut changed = BTreeSet::new();
        let mut discharged = BTreeSet::new();
        let context = &self.scopes[scope].context;
        *work = work.checked_sub(uses.len())?;
        for w in uses {
            let f = &self.facts[w.id];
            *work = work.checked_sub((1 + f.support.len()).saturating_mul(1 + w.under.len()))?;
            discharged.extend(w.under.iter().copied());
            for &a in &f.support {
                if w.under.contains(&a) {
                    continue;
                }
                if self.ancestor(self.facts[a].scope, scope) {
                    bound.insert(a);
                } else if let Some(&b) = w.under.iter().find(|&&b| self.label(a) == self.label(b)) {
                    changed.insert([a, b]);
                } else {
                    let b = *context.get(&self.label(a))?;
                    changed.insert([a, b]);
                    bound.insert(b);
                }
            }
        }
        Some(Bindings {
            support: bound.into_iter().collect(),
            changed: changed.into_iter().collect(),
            discharged: discharged.into_iter().collect(),
        })
    }

    // Keep the one-opening-per-layer rule on a borrowed chain. Numeric
    // scope order is meaningful only after mapping to the destination.
    pub(super) fn mapped_cursor<'p>(
        &'p self,
        mut f: &'p Fact<'a>,
        scope: usize,
        work: &mut usize,
    ) -> Option<usize> {
        if f.cursor == 0 || self.ancestor(f.scope, scope) {
            return Some(f.cursor);
        }
        let mut cursor = 0;
        while f.cursor != 0 {
            *work = work.checked_sub(1)?;
            match f.origin {
                Origin::Opened { source, assumption } => {
                    let b = *self.scopes[scope].context.get(&self.label(assumption))?;
                    cursor = cursor.max(self.facts[b].scope);
                    f = &self.facts[source];
                }
                Origin::Part { source, .. } => f = &self.facts[source],
                _ => return None,
            }
        }
        Some(cursor)
    }

    // Deduplicate placements of THIS written line only. Distinct proofs
    // under different sets of hypotheses must remain independently usable.
    pub(super) fn duplicate_site(&mut self, fact: &Fact) -> Result<bool> {
        if !matches!(
            fact.origin,
            Origin::Application { .. }
                | Origin::Selected { .. }
                | Origin::Substitution { .. }
                | Origin::Equivalence { .. }
        ) {
            return Ok(false);
        }
        let labels = |f: &Fact| {
            f.support
                .iter()
                .map(|&a| self.label(a))
                .collect::<BTreeSet<_>>()
        };
        let wanted = labels(fact);
        let mut cost = 0usize;
        let found = self
            .facts
            .iter()
            .rev()
            .take_while(|old| old.span == fact.span)
            .any(|old| {
                cost = cost.saturating_add(1 + old.support.len());
                // One unpack publishes two formulas with identical support.
                old.formula == fact.formula && labels(old) == wanted
            });
        self.charge(cost, &fact.span)?;
        Ok(found)
    }
}
