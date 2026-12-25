//! R-STEPS-29. [Pfenning2023NaturalDeduction] §5. The evidence of a cover
//! the judge accepted, one group for each case, and what a refused one lacks.
use super::*;
use caffeine_propagator::ArmEvidence;

impl<'a> Proof<'a> {
    // A case proved at its own place discharges what that place supposes.
    pub(in crate::replay) fn arms(&self, scope: usize, cover: &Cover) -> Vec<Vec<Witness>> {
        let arms = cover.arms.iter().map(|arm| match arm {
            ArmEvidence::Rows(rows) => self.witnesses(scope, rows),
            ArmEvidence::Place(place, rows) => self.discharged(*place, rows),
            _ => unreachable!("an accepted cover has every case"),
        });
        arms.collect()
    }

    pub(in crate::replay) fn discharged(&self, place: usize, rows: &[usize]) -> Vec<Witness> {
        let guards = self.scopes[place].guards().into_iter();
        guards.fold(self.witnesses(place, rows), discharge_at)
    }
}

impl<'a> LineCheck<'_, 'a> {
    // The claim was known before the split, and no case shows it from what
    // it supposes. The judge accepts that, so only warn.
    pub(super) fn idle_split(
        &self,
        proof: &mut Proof<'a>,
        cover: &Cover,
        partners: &[Vec<Witness>],
        stated: bool,
    ) -> Result<Option<Notice>> {
        let open =
            || !Core::follows(&proof.forms, &[], self.reason, &mut LINE.clone()).unwrap_or(false);
        if stated && open() {
            return Ok(None);
        }
        let size = 1 + self.target.to_string().len();
        proof.charge(proof.facts.len().saturating_mul(size), self.span)?;
        let key = Key::of(self.target);
        let mut assumptions = vec![];
        for arm in &cover.arms {
            let ArmEvidence::Place(place, _) = arm else {
                return Ok(None);
            };
            let guards = proof.scopes[*place].guards();
            let uses = |fact: &Fact| fact.support.iter().any(|row| guards.contains(row));
            let shows = |fact: &Fact| fact.key.projects(&key) && uses(fact);
            let mut own = proof.facts.iter();
            if own.any(|f| proof.ancestor(*place, f.scope) && shows(f)) {
                return Ok(None);
            }
            assumptions.extend(guards);
        }
        let rows = partners.iter().flatten().map(|w| w.id);
        let witnesses: BTreeSet<_> = rows.filter(|id| !assumptions.contains(id)).collect();
        let uses = |id: &usize| {
            let mut support = proof.facts[*id].support.iter();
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

    // Prefer an unmet obligation over asking for Q under Q.
    pub(super) fn missing_case(&self, proof: &Proof<'a>, scope: usize, cover: &Cover) -> String {
        let Formula::Or(parts) = self.reason else {
            unreachable!("only an `or` has cases");
        };
        let shown =
            |arm: &ArmEvidence| matches!(arm, ArmEvidence::Rows(_) | ArmEvidence::Place(..));
        let mut open = parts.iter().zip(&cover.arms).filter(|(_, arm)| !shown(arm));
        let (part, arm) = open.next().expect("a case without a proof");
        let next = open.find(|(_, arm)| matches!(arm, ArmEvidence::Missing));
        let next = next.map(|(part, _)| part);
        let missing = |part: &Formula| {
            format!(
                "The cases cover all possibilities. Still need {} under {part}.",
                self.target
            )
        };
        if matches!(arm, ArmEvidence::ByForm) {
            if !matches!(self.target, Formula::False)
                && let Some(other) = next
                && !proof.supposed(scope, &Key::of(other))
            {
                return missing(other);
            }
            return format!(
                "The case {part} gives {} immediately. Use one block with explicit arms for this split.",
                self.target
            );
        }
        let gap = match (arm, next) {
            (ArmEvidence::Given, Some(other)) => other,
            _ => part,
        };
        let mut message = missing(gap);
        if matches!(self.target, Formula::False) {
            message.push_str(
                " To derive false, the conflicting facts must be available in one scope.",
            );
        }
        message
    }
}

impl<'a> Proof<'a> {
    // Whether a flat supposition directly under this scope has this key.
    fn supposed(&self, scope: usize, key: &Key) -> bool {
        self.scopes.iter().any(|s| {
            s.parent == Some(scope)
                && s.arm.is_none()
                && s.assumption.is_some_and(|a| self.facts[a].key == *key)
        })
    }
}
