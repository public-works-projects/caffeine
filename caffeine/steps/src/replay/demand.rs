//! R-STEPS-23. [Pfenning2023NaturalDeduction], p. 4. Discharge
//! supplies a conditional. Using a proved antecedent to obtain the
//! consequent requires a written application. An ordinary lookup
//! sees only the destination path in the committed prefix.
mod discharge;
use super::*;
use crate::key::Key;

type Evidence = Vec<Option<Vec<usize>>>;

impl<'a> Fact<'a> {
    // Only whole alternatives, positive projections and iff directions.
    // Never descend through an unproved conditional or negated iff.
    pub(super) fn clauses(&self) -> impl Iterator<Item = &Key<'a>> {
        let parts = match &self.key {
            Key::And(parts) => parts.as_slice(),
            key => std::slice::from_ref(key),
        };
        parts
            .iter()
            .chain(&self.directions)
            .filter(|key| matches!(key, Key::Or(_)))
    }
}

struct Demand<'p, 'a> {
    proof: &'p Proof<'a>,
    scope: usize,
    end: usize,
    depth: usize,
    work: &'p mut usize,
}

impl Demand<'_, '_> {
    fn charge(&mut self, amount: usize) -> Option<()> {
        *self.work = self.work.checked_sub(amount)?;
        Some(())
    }

    // Prefer the highest visible occurrence, then the earliest one.
    fn exact(&mut self, accept: &impl Fn(usize) -> bool) -> Option<Option<Vec<usize>>> {
        self.charge(self.end)?;
        let mut best = None;
        for (id, f) in self.proof.facts[..self.end].iter().enumerate() {
            if accept(id) && self.proof.ancestor(f.scope, self.scope) {
                let key = (f.scope, id);
                if best.is_none_or(|old| key < old) {
                    best = Some(key);
                }
            }
        }
        Some(best.map(|(_, id)| vec![id]))
    }

    fn formula(&mut self, f: &Formula) -> Option<Option<Vec<usize>>> {
        let size = f.to_string().len();
        self.charge(self.end.saturating_mul(size))?;
        let target = Key::of(f);
        let facts = &self.proof.facts;
        if let Some(ids) = self.exact(&|i| facts[i].key == target)? {
            return Some(Some(ids));
        }
        if let Some(ids) = self.exact(&|i| facts[i].key.projects(&target))? {
            return Some(Some(ids));
        }
        if let Some(ids) = self.exact(&|i| facts[i].directions.binary_search(&target).is_ok())? {
            return Some(Some(ids));
        }
        // Grouping cannot decide whether a known disjunction is
        // included in a larger one. Never weaken the empty clause.
        if matches!(target, Key::Or(_)) {
            let mut hits = vec![false; self.end];
            for (i, fact) in facts[..self.end].iter().enumerate() {
                for clause in fact.clauses() {
                    self.charge(size)?;
                    if target.removed(clause).is_some() {
                        hits[i] = true;
                        break;
                    }
                }
            }
            if let Some(ids) = self.exact(&|i| hits[i])? {
                return Some(Some(ids));
            }
        }
        if self.scope != 0
            && let Some(ids) = self.under_assumptions(&target)?
        {
            return Some(Some(ids));
        }
        if let Some(ids) = self
            .proof
            .discharge(self.scope, self.end, &target, self.depth, self.work)?
        {
            return Some(Some(ids));
        }
        self.structural(f, &target)
    }

    fn structural(&mut self, f: &Formula, target: &Key) -> Option<Option<Vec<usize>>> {
        match f {
            Formula::And(parts) => {
                let mut joined = vec![];
                for part in parts {
                    let Some(ids) = self.formula(part)? else {
                        return Some(None);
                    };
                    joined.extend(ids);
                }
                Some(Some(joined))
            }
            Formula::Or(parts) => {
                for part in parts {
                    if let Some(ids) = self.formula(part)? {
                        return Some(Some(ids));
                    }
                }
                Some(None)
            }
            // A negative spelling may ask for a conjunction or
            // disjunction. Re-enter only at a structural root, never
            // recurse on a signed atom, constant or unexpanded iff.
            _ => match target.formula() {
                normal @ (Formula::And(_) | Formula::Or(_)) => self.structural(&normal, target),
                _ => Some(None),
            },
        }
    }

    // R-STEPS-21. The tree shows authored openings only. A checked
    // clause can justify a demand under the current assumptions without
    // adding a row. Never consult siblings or the goal, or chain guesses.
    fn under_assumptions(&mut self, target: &Key) -> Option<Option<Vec<usize>>> {
        let facts = &self.proof.facts;
        for (id, fact) in facts[..self.end].iter().enumerate() {
            if !self.proof.ancestor(fact.scope, self.scope) {
                continue;
            }
            let mut clauses = fact.clauses().peekable();
            if clauses.peek().is_none() {
                continue;
            }
            self.charge(fact.formula.to_string().len())?;
            for clause in clauses {
                let Some(removed) = clause.removed(target) else {
                    continue;
                };
                let needed = match removed.as_slice() {
                    [item] => item.negated(),
                    _ => Key::Or(removed.into_iter().cloned().collect()).negated(),
                };
                let mut scope = self.scope;
                while scope > fact.cursor {
                    let a = self.proof.scopes[scope].assumption?;
                    self.charge(1)?;
                    if a < self.end && facts[a].key.projects(&needed) {
                        return Some(Some(vec![id, a]));
                    }
                    scope = self.proof.scopes[scope].parent?;
                }
            }
        }
        Some(None)
    }
}

impl<'a> Proof<'a> {
    fn demand<'p>(
        &'p self,
        scope: usize,
        end: usize,
        depth: usize,
        work: &'p mut usize,
    ) -> Demand<'p, 'a> {
        Demand {
            proof: self,
            scope,
            end,
            depth,
            work,
        }
    }

    pub(crate) fn visible_support(
        &self,
        scope: usize,
        formula: &Formula,
        end: usize,
        work: &mut usize,
    ) -> Result<Option<Vec<usize>>> {
        self.demand(scope, end, 0, work)
            .formula(formula)
            .ok_or_else(|| self.exhausted())
    }

    fn exhausted(&self) -> crate::Diagnostic {
        crate::Diagnostic {
            span: self.span.clone(),
            status: "unsupported",
            message: "Steps demand work limit exceeded".into(),
        }
    }

    pub(super) fn query(
        &mut self,
        span: &Span,
        lookup: impl Fn(&Formula) -> bool,
    ) -> Result<Evidence> {
        self.query_fact(span, |fact| lookup(&fact.formula))
    }

    pub(super) fn query_fact(
        &mut self,
        span: &Span,
        lookup: impl Fn(&Fact) -> bool,
    ) -> Result<Evidence> {
        let mut work = self.work;
        let mut results = vec![];
        let hits: Vec<_> = self.facts.iter().map(lookup).collect();
        for scope in 0..self.scopes.len() {
            let Some(ids) = self
                .demand(scope, self.facts.len(), 0, &mut work)
                .exact(&|id| hits[id])
            else {
                return fail(
                    "unsupported",
                    span.clone(),
                    "Steps demand work limit exceeded",
                );
            };
            results.push(ids);
        }
        self.work = work;
        Ok(results)
    }

    pub(super) fn available(&mut self, needed: &Formula, span: &Span) -> Result<Evidence> {
        let mut work = self.work;
        let mut result = vec![];
        for scope in 0..self.scopes.len() {
            result.push(
                self.visible_support(scope, needed, self.facts.len(), &mut work)
                    .map_err(|mut e| {
                        e.span = span.clone();
                        e
                    })?,
            );
        }
        self.work = work;
        Ok(result)
    }
}
