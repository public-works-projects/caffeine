//! R-STEPS-29. [Pfenning2023NaturalDeduction] §5. Apply disjunction
//! elimination only to the author's alternatives, at one destination.
use super::*;
use crate::core::{ArmEvidence, Cover, Line};

impl<'a> LineCheck<'_, 'a> {
    pub(super) fn cases(
        &mut self,
        proof: &mut Proof<'a>,
        scope: usize,
        evidence: Option<&[Witness]>,
    ) -> Result<Option<Origin<'a>>> {
        let Formula::Or(parts) = self.reason else {
            return Ok(None);
        };
        let label = match &self.citation {
            Citation::Rule(_) => return Ok(None),
            Citation::Local => self.reason.to_string(),
        };
        let Some(Cover { cited, arms }) = self.cover(proof, scope, evidence.is_some())? else {
            self.failure.get_or_insert_with(|| {
                format!(
                    "Could not establish that {label} covers every case here. \
                         Prove the disjunction first or split the proof explicitly."
                )
            });
            return Ok(None);
        };
        let witnesses =
            evidence.map_or_else(|| proof.witnesses(scope, &cited), <[Witness]>::to_vec);
        let mut site = Site {
            proof,
            scope,
            target: self.target,
            reason: self.reason,
            span: self.span,
            cited: &witnesses,
            unused: vec![],
            issue: &mut self.issue,
        };
        let mut groups = vec![];
        let mut remaining = parts.iter().zip(arms);
        while let Some((part, arm)) = remaining.next() {
            if let ArmEvidence::Rows(ids) = arm {
                groups.push(site.proof.witnesses(scope, &ids));
            } else if let Some(group) = site.arm(part)? {
                groups.push(group);
            } else {
                let next_gap =
                    remaining.find_map(|(p, a)| matches!(a, ArmEvidence::Missing).then_some(p));
                self.failure = Some(site.missing_case(part, arm, next_gap));
                return Ok(None);
            }
        }
        Ok(Some(site.selected("cover", label, groups)))
    }

    pub(super) fn cover(
        &mut self,
        proof: &mut Proof<'a>,
        scope: usize,
        supplied: bool,
    ) -> Result<Option<Cover>> {
        let Formula::Or(parts) = self.reason else {
            return Ok(None);
        };
        let floor = proof.active;
        let cover = proof.with_core(|proof, core| {
            let line = Line {
                claim: self.target,
                reason: Reason::Local(self.reason),
                floor,
                usable: &|row, scope| proof.usable(row, scope),
            };
            core.cover(scope, parts, supplied, line, &mut self.work)
        });
        cover.or_else(|_| fail("unsupported", self.span.clone(), LIMIT))
    }
}

impl<'a> Site<'_, 'a> {
    // Diagnostics only. Prefer an unmet obligation over asking for
    // Q under Q. Never guess about a possible flat discharge or a
    // refutation, both of which have additional evidence paths below.
    fn missing_case(
        &self,
        part: &Formula<'a>,
        arm: ArmEvidence,
        next_gap: Option<&Formula<'a>>,
    ) -> String {
        let missing = |part: &Formula| {
            format!(
                "The cases cover all possibilities. Still need {} under {part}.",
                self.target
            )
        };
        if matches!(arm, ArmEvidence::ByForm) {
            if !matches!(self.target, Formula::False)
                && let Some(other) = next_gap
                && !self.has_flat_case(other)
            {
                return missing(other);
            }
            return format!(
                "The case {part} gives {} immediately. Use one block with explicit arms for this split.",
                self.target
            );
        }
        let gap = match (arm, next_gap) {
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

    fn has_flat_case(&self, part: &Formula) -> bool {
        let key = Key::of(part);
        self.proof.scopes.iter().any(|s| {
            s.parent == Some(self.scope)
                && s.arm.is_none()
                && s.assumption
                    .is_some_and(|id| self.proof.facts[id].key == key)
        })
    }

    fn arm(&mut self, part: &Formula<'a>) -> Result<Option<Vec<Witness>>> {
        // R-STEPS-30. [Pfenning2023NaturalDeduction] Negation is
        // implication to false. Demand the whole refutation here, e.g.
        // A proves A ∨ B against the arm ¬(A ∨ B). Keep every binder.
        if matches!(self.target, Formula::False)
            && let Some(ids) = self.support(self.scope, &Formula::Not(Box::new(part.clone())))?
        {
            return Ok(Some(ids));
        }
        Ok(self
            .cover(std::slice::from_ref(part))?
            .and_then(|mut arms| arms.pop()))
    }
}
