//! R-STEPS-14/19. [Pfenning2023NaturalDeduction] Natural Deduction,
//! pp. 4–5, hypothetical substitution. A checked line may be reused
//! wherever its actual open assumptions have independent proofs.
//! Never treat a requested goal, or the line being checked, as evidence.
use super::*;

type Evidence = Vec<Option<Vec<usize>>>;

struct Demand<'p, 'a> {
    proof: &'p Proof<'a>,
    scope: usize,
    end: usize,
    // Indexed by the fact ID of the discharged assumption. Each entry
    // references only already-grounded evidence at this destination.
    bindings: BTreeMap<usize, Vec<usize>>,
    work: &'p mut usize,
}

impl Demand<'_, '_> {
    fn charge(&mut self, amount: usize) -> Option<()> {
        *self.work = self.work.checked_sub(amount)?;
        Some(())
    }

    // Return the source first, then its substitution witnesses. The source
    // keeps its original scope and identity at all later cursors.
    fn exact(&mut self, accept: &impl Fn(usize, &Formula) -> bool) -> Option<Option<Vec<usize>>> {
        self.charge(self.end)?;
        let mut best = None;
        for (id, f) in self.proof.facts[..self.end].iter().enumerate() {
            if !accept(id, &f.formula) {
                continue;
            }
            self.charge(f.support.len() + 1)?;
            let direct = self.proof.ancestor(f.scope, self.scope);
            if !direct && !f.support.iter().all(|a| self.bindings.contains_key(a)) {
                continue;
            }
            let key = (!direct, f.scope, id);
            if best.is_none_or(|prior| key < prior) {
                best = Some(key)
            }
        }
        let Some((lift, _, id)) = best else {
            return Some(None);
        };
        let mut ids = vec![id];
        if lift {
            let mut used = BTreeSet::new();
            for assumption in &self.proof.facts[id].support {
                self.charge(self.bindings[assumption].len())?;
                let path = &self.bindings[assumption];
                used.extend(path.iter().copied());
            }
            ids.extend(used);
        }
        Some(Some(ids))
    }

    fn formula(&mut self, f: &Formula) -> Option<Option<Vec<usize>>> {
        self.charge(self.end.saturating_mul(f.to_string().len()))?;
        if let Some(ids) = self.exact(&|_, prior| prior == f)? {
            return Some(Some(ids));
        }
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
            _ => Some(None),
        }
    }

    // Only open hypotheses can create new obligations. A cycle of
    // hypothetical proofs without an independent seed never starts.
    fn ground(&mut self) -> Option<()> {
        let mut todo = vec![];
        for (edge, s) in self.proof.scopes.iter().enumerate().skip(1) {
            let Some(a) = s.assumption else { continue };
            if a >= self.end {
                break;
            }
            if self.proof.ancestor(edge, self.scope) {
                self.bindings.insert(a, vec![a]);
            } else {
                todo.push(a);
            }
        }
        loop {
            self.charge(todo.len() + 1)?;
            let mut pending = vec![];
            for &a in &todo {
                let premise = &self.proof.facts[a].formula;
                if let Some(mut ids) = self.formula(premise)? {
                    ids.sort_unstable();
                    ids.dedup();
                    self.bindings.insert(a, ids);
                } else {
                    pending.push(a)
                }
            }
            if todo.len() == pending.len() {
                return Some(());
            }
            todo = pending;
        }
    }
}

impl<'a> Proof<'a> {
    fn demand<'p>(
        &'p self,
        scope: usize,
        end: usize,
        work: &'p mut usize,
    ) -> Option<Demand<'p, 'a>> {
        let mut demand = Demand {
            proof: self,
            scope,
            end,
            bindings: BTreeMap::new(),
            work,
        };
        demand.ground()?;
        Some(demand)
    }

    pub(crate) fn visible_support(
        &self,
        scope: usize,
        formula: &Formula,
        end: usize,
        work: &mut usize,
    ) -> Result<Option<Vec<usize>>> {
        self.demand(scope, end, work)
            .and_then(|mut d| d.formula(formula))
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
        let mut work = self.work;
        let mut results = vec![];
        let hits: Vec<_> = self.facts.iter().map(|f| lookup(&f.formula)).collect();
        for scope in 0..self.scopes.len() {
            let Some(ids) = self
                .demand(scope, self.facts.len(), &mut work)
                .and_then(|mut d| d.exact(&|id, _| hits[id]))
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
