//! Only proof constructors that need actual binders or replacement sites.
use super::*;
use crate::key::Key;
use crate::replace::{equivalent, grouped, matches};

pub(super) struct Site<'p, 'a> {
    pub proof: &'p mut Proof<'a>,
    pub scope: usize,
    pub target: &'p Formula<'a>,
    pub reason: &'p Formula<'a>,
    pub span: &'p Span,
    pub cited: &'p [Witness],
    pub unused: Vec<usize>,
    pub issue: &'p mut Option<String>,
}

impl<'a> Site<'_, 'a> {
    pub(super) fn selected(
        &self,
        reading: &'static str,
        label: String,
        partners: Vec<Vec<Witness>>,
    ) -> Origin<'a> {
        Origin::Selected {
            premise_rebinding: None,
            reading,
            citation: label,
            cited: self.cited.to_vec(),
            partners,
        }
    }

    // [Pfenning2023NaturalDeduction] §5, elimination of disjunction.
    // The caller must establish the major premise before discharge.
    pub(super) fn cover(&mut self, parts: &[Formula<'a>]) -> Result<Option<Vec<Vec<Witness>>>> {
        let mut groups = vec![];
        for part in parts {
            let key = Key::of(part);
            let mut found = false;
            let mut hit = None;
            self.proof.charge(
                self.proof
                    .scopes
                    .len()
                    .saturating_mul(1 + part.to_string().len()),
                self.span,
            )?;
            for child in 1..self.proof.scopes.len() {
                let edge = &self.proof.scopes[child];
                if edge.arm.is_some() || edge.parent != Some(self.scope) {
                    continue;
                }
                let a = edge.assumption.unwrap();
                if self.proof.facts[a].key != key {
                    continue;
                }
                found = true;
                if let Some(ids) = self.arm_support(child, a)? {
                    let mut work = self.proof.work;
                    let Some(bound) = self.proof.bindings(child, &ids, &mut work) else {
                        return fail(
                            "unsupported",
                            self.span.clone(),
                            "Steps cover binding limit exceeded",
                        );
                    };
                    self.proof.work = work;
                    if !bound.support.contains(&a) {
                        self.unused.push(a);
                    }
                    hit = Some(discharge_at(ids, a));
                    break;
                }
            }
            let Some(ids) = hit else {
                self.issue.get_or_insert_with(|| {
                    if found {
                        format!("Cover still needs {} under {part}", self.target)
                    } else {
                        format!("Cover needs a direct supposition of {part} here")
                    }
                });
                return Ok(None);
            };
            groups.push(ids);
        }
        Ok(Some(groups))
    }

    // An inherited result must not hide an actual proof using the arm.
    // Prefer that proof before ordinary structural demand at this child.
    pub(super) fn arm_support(
        &mut self,
        child: usize,
        assumption: usize,
    ) -> Result<Option<Vec<Witness>>> {
        let size = self.target.to_string().len() + 1;
        self.proof
            .charge(self.proof.facts.len().saturating_mul(size), self.span)?;
        let key = Key::of(self.target);
        if let Some(id) = self.proof.facts.iter().position(|f| {
            f.scope == child
                && f.support.binary_search(&assumption).is_ok()
                && (f.key.projects(&key) || f.directions.binary_search(&key).is_ok())
        }) {
            return Ok(Some(rows(&[id])));
        }
        // The dependent proof may have been drawn once on a different
        // path. Prefer it over a vacuous inherited result as well.
        let mut work = self.proof.work;
        for (id, f) in self.proof.facts.iter().enumerate() {
            if self.proof.ancestor(f.scope, child)
                || !(f.key.projects(&key) || f.directions.binary_search(&key).is_ok())
            {
                continue;
            }
            let Some(visible) = self.proof.visible(f, child, &mut work) else {
                return fail(
                    "unsupported",
                    self.span.clone(),
                    "Steps arm work limit exceeded",
                );
            };
            if visible
                && f.support.iter().any(|&a| {
                    a == assumption
                        || (!self.proof.ancestor(self.proof.facts[a].scope, child)
                            && self.proof.label(a) == self.proof.label(assumption))
                })
            {
                self.proof.work = work;
                return Ok(Some(rows(&[id])));
            }
        }
        self.proof.work = work;
        self.support(child, self.target)
    }

    pub(super) fn support(&mut self, scope: usize, f: &Formula) -> Result<Option<Vec<Witness>>> {
        let mut work = self.proof.work;
        let result = self
            .proof
            .visible_support(scope, f, self.proof.facts.len(), &mut work);
        self.proof.work = work;
        result.map_err(|mut e| {
            e.span = self.span.clone();
            e
        })
    }
    // The comparison key cannot supply a syntactic replacement site.
    // Both input and rewriting equation must be actual rows.
    pub(super) fn replacement(&mut self) -> Result<Option<Origin<'a>>> {
        let swaps = self.proof.swaps_at(self.scope, self.span)?;
        if swaps.is_empty() {
            return Ok(None);
        }
        let size = self.reason.to_string().len() + self.target.to_string().len();
        self.proof
            .charge(swaps.len().saturating_mul(size), self.span)?;
        let key = Key::of(self.reason);
        let stated = self.proof.rows_with(self.scope, &key, self.span)?;
        let states = |&id: &usize| {
            let mut views = self.proof.facts[id].views();
            views.any(|view| grouped(view, self.reason))
        };
        let Some(input) = stated.into_iter().find(states) else {
            return Ok(None);
        };
        for id in swaps {
            let candidate = &self.proof.facts[id].formula;
            if grouped(candidate, self.reason) {
                continue;
            }
            let reading = match (candidate, self.reason.atom(), self.target.atom()) {
                (Formula::Atomic(eq @ Atom::Equal(..)), Some(before), Some(after))
                    if matches(before, after, eq) =>
                {
                    "substitution"
                }
                (Formula::Iff(left, right), _, _)
                    if equivalent(self.reason, self.target, left, right) =>
                {
                    "equivalence"
                }
                _ => continue,
            };
            return Ok(Some(Origin::Selected {
                premise_rebinding: None,
                reading,
                citation: self.reason.to_string(),
                cited: rows(&[input]),
                partners: vec![rows(&[id])],
            }));
        }
        Ok(None)
    }

    // Discharge only a real opening of the cited premise. No premise
    // may borrow its own proof from inside this child.
    pub(super) fn child(&mut self, reason: &Key) -> Result<Option<Origin<'a>>> {
        self.proof.charge(self.proof.scopes.len(), self.span)?;
        for child in 1..self.proof.scopes.len() {
            let edge = &self.proof.scopes[child];
            if edge.arm.is_some() || edge.parent != Some(self.scope) {
                continue;
            }
            let a = edge.assumption.unwrap();
            if self.proof.facts[a].key != *reason {
                continue;
            }
            if let Some(ids) = self.arm_support(child, a)? {
                let mut work = self.proof.work;
                let Some(inputs) = self.proof.bindings(child, &ids, &mut work) else {
                    return fail(
                        "unsupported",
                        self.span.clone(),
                        "Steps partner binding limit exceeded",
                    );
                };
                self.proof.work = work;
                if !inputs.support.contains(&a) {
                    if let Some(origin) = self.rebind(a)? {
                        return Ok(Some(origin));
                    }
                    continue;
                }
                return Ok(Some(self.selected(
                    "discharge",
                    self.reason.to_string(),
                    vec![discharge_at(ids, a)],
                )));
            }
        }
        Ok(None)
    }
}

impl<'a> Site<'_, 'a> {
    pub(super) fn constructor(
        &mut self,
        notices: &mut Vec<Notice>,
        exhaustive: bool,
    ) -> Result<Option<Origin<'a>>> {
        if self.reason.same_key(self.target) {
            return Ok(None);
        }
        if let Formula::Or(parts) = self.reason
            && self.proof.scopes.len() > 1
            && (exhaustive || !self.cited.is_empty())
            && let Some(groups) = self.cover(parts)?
        {
            if exhaustive && parts.len() == 2 && self.unused.len() == parts.len() {
                let witnesses = groups
                    .iter()
                    .flatten()
                    .map(|w| w.id)
                    .filter(|id| !self.unused.contains(id))
                    .collect::<BTreeSet<_>>();
                notices.push(Notice::IdleCover {
                    assumptions: self.unused.clone(),
                    witnesses: witnesses.into_iter().collect(),
                });
            }
            return Ok(Some(self.selected(
                "cover",
                self.reason.to_string(),
                groups,
            )));
        }
        if self.cited.is_empty() {
            return Ok(None);
        }
        if let Some(origin) = self.replacement()? {
            return Ok(Some(origin));
        }
        self.child(&Key::of(self.reason))
    }
}

// [Pfenning2004Hypotheses] §2.3. Substitute an actual hypothesis
// for an identical direct input of a derivation checked after it
// opened. The higher placement may have hidden this use in the child.
// Keep the parent derivation's full support, even if redundant.
impl<'a> Site<'_, 'a> {
    fn rebind(&mut self, a: usize) -> Result<Option<Origin<'a>>> {
        let size = 1 + self.reason.to_string().len();
        self.proof.charge(
            self.proof
                .facts
                .len()
                .saturating_mul(1 + self.target.to_string().len()),
            self.span,
        )?;
        let mut work = self.proof.work;
        let facts = &self.proof.facts;
        let key = Key::of(self.target);
        for (id, fact) in facts.iter().enumerate().skip(a + 1) {
            let partners = match &fact.origin {
                Origin::Application { partners, .. }
                | Origin::Selected {
                    reading: "wide",
                    partners,
                    ..
                } => partners,
                _ => continue,
            };
            if fact.scope != self.scope || fact.key != key {
                continue;
            }
            for input in partners.iter().flatten() {
                let Some(left) = work.checked_sub(size) else {
                    return fail(
                        "unsupported",
                        self.span.clone(),
                        "Steps discharge work limit exceeded",
                    );
                };
                work = left;
                if !input.under.is_empty() || facts[input.id].formula != facts[a].formula {
                    continue;
                }
                self.proof.work = work;
                return Ok(Some(Origin::Selected {
                    reading: "discharge",
                    citation: self.reason.to_string(),
                    cited: self.cited.to_vec(),
                    partners: vec![discharge_at(rows(&[id]), a)],
                    premise_rebinding: Some([input.id, a]),
                }));
            }
        }
        self.proof.work = work;
        Ok(None)
    }
}
