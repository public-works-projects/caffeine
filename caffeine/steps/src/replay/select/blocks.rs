//! R-STEPS-33. [Pfenning2023NaturalDeduction] §§3–5. Each discharge
//! names a real sealed proof. One ordered cover consumes one block.
use super::*;

impl<'a> Proof<'a> {
    fn sealed(
        &mut self,
        child: usize,
        goal: &Formula,
        span: &Span,
    ) -> Result<Option<Vec<Witness>>> {
        let arm = self.scopes[child].arm.as_ref().unwrap();
        let Some(end) = arm.end else { return Ok(None) };
        let mut work = self.work;
        let result = self
            .visible_support(child, goal, end, &mut work)
            .map_err(|mut err| {
                err.span = span.clone();
                err
            })?;
        self.work = work;
        let Some(mut ids) = result else {
            return Ok(None);
        };
        let guards = arm.guards.clone();
        self.charge(guards.len().saturating_mul(ids.len() + guards.len()), span)?;
        for a in guards {
            ids = discharge_at(ids, a);
        }
        Ok(Some(ids))
    }
}

// The claim was known before the block, and no arm shows it from its case.
impl<'a> Proof<'a> {
    fn idle_block(
        &mut self,
        children: &[usize],
        claim: &Formula<'a>,
        partners: &[Vec<Witness>],
        span: &Span,
    ) -> Result<Option<Notice>> {
        let size = 1 + claim.to_string().len();
        self.charge(self.facts.len().saturating_mul(size), span)?;
        let key = Key::of(claim);
        let mut assumptions = vec![];
        for &child in children {
            let guards = self.scopes[child].guards();
            let uses = |fact: &Fact| fact.support.iter().any(|row| guards.contains(row));
            let shows = |fact: &Fact| fact.key.projects(&key) && uses(fact);
            let own = self.facts.iter().filter(|f| self.ancestor(child, f.scope));
            if own.into_iter().any(shows) {
                return Ok(None);
            }
            assumptions.extend(guards);
        }
        let rows = partners.iter().flatten().map(|w| w.id);
        let witnesses: BTreeSet<_> = rows.filter(|id| !assumptions.contains(id)).collect();
        let uses = |id: &usize| {
            let mut support = self.facts[*id].support.iter();
            support.any(|row| assumptions.contains(row))
        };
        if witnesses.iter().any(uses) {
            return Ok(None);
        }
        Ok(Some(Notice::IdleCover {
            assumptions,
            witnesses: witnesses.into_iter().collect(),
        }))
    }
}

impl<'a> LineCheck<'_, 'a> {
    pub(super) fn block_exit(
        &mut self,
        proof: &mut Proof<'a>,
        scope: usize,
        evidence: Option<&[Witness]>,
        notices: &mut Vec<Notice>,
    ) -> Result<Option<Origin<'a>>> {
        if !matches!(self.citation, Citation::Local) || !proof.has_blocks {
            return Ok(None);
        }
        proof.charge(proof.scopes.len() + proof.facts.len(), self.span)?;
        let mut blocks = BTreeMap::<usize, Vec<usize>>::new();
        for (child, s) in proof.scopes.iter().enumerate() {
            if s.parent == Some(scope)
                && let Some(arm) = &s.arm
                && arm.end.is_some()
            {
                blocks.entry(arm.block_id).or_default().push(child);
            }
        }
        if blocks.is_empty() {
            return Ok(None);
        }
        if let Some((head, tail)) = self.conditional() {
            for &child in blocks.values().rev().flatten() {
                let path = proof.path(child);
                proof.charge(
                    1 + path.to_string().len() + head.to_string().len(),
                    self.span,
                )?;
                if !path.same_key(head) {
                    continue;
                }
                if let Some(cited) = proof.sealed(child, tail, self.span)? {
                    return Ok(Some(Origin::Selected {
                        reading: "discharge",
                        citation: self.reason.to_string(),
                        cited,
                        partners: vec![],
                        premise_rebinding: None,
                    }));
                }
                break;
            }
        }
        let Formula::Or(parts) = self.reason else {
            return Ok(None);
        };
        for children in blocks.values().rev() {
            if children.len() != parts.len() {
                continue;
            }
            proof.charge(1 + self.reason.to_string().len(), self.span)?;
            if !children
                .iter()
                .zip(parts)
                .all(|(&id, part)| proof.path(id).same_key(part))
            {
                continue;
            }
            let origin = self.join(proof, scope, children, evidence)?;
            let known = !notices.is_empty();
            if let Some(Origin::Selected { partners, .. }) = &origin
                && self.exhaustive
                && known
            {
                notices.extend(proof.idle_block(children, self.target, partners, self.span)?);
            }
            return Ok(origin);
        }
        Ok(None)
    }

    // The written citation can name the conditional itself or its body.
    // A negative target is a refutation of the whole guard.
    fn conditional(&self) -> Option<(&Formula<'a>, &Formula<'a>)> {
        if self.target.same_key(self.reason)
            && let Formula::Implies(h, t) = self.reason
        {
            return Some((h, t));
        }
        let (head, tail) = match self.target {
            Formula::Implies(h, t) => (h.as_ref(), t.as_ref()),
            Formula::Not(h) => (h.as_ref(), &Formula::False),
            _ => return None,
        };
        (tail.same_key(self.reason) || self.target.same_key(self.reason)).then_some((head, tail))
    }

    fn join(
        &mut self,
        proof: &mut Proof<'a>,
        scope: usize,
        children: &[usize],
        evidence: Option<&[Witness]>,
    ) -> Result<Option<Origin<'a>>> {
        let cited = if self.exhaustive {
            evidence.unwrap_or_default().to_vec()
        } else {
            let Some(cover) = self.cover(proof, scope, evidence.is_some())? else {
                return Ok(None);
            };
            evidence.map_or_else(|| proof.witnesses(scope, &cover.cited), <[Witness]>::to_vec)
        };
        let mut partners = vec![];
        for &child in children {
            let Some(ids) = proof.sealed(child, self.target, self.span)? else {
                self.failure = Some(format!(
                    "Still need {} in the arm under {}",
                    self.target,
                    proof.path(child)
                ));
                return Ok(None);
            };
            partners.push(ids);
        }
        Ok(Some(Origin::Selected {
            reading: "cover",
            citation: self.reason.to_string(),
            cited,
            partners,
            premise_rebinding: None,
        }))
    }
}
