//! R-STEPS-29. [Pfenning2023NaturalDeduction] §5. Apply disjunction
//! elimination only to the author's alternatives, at one destination.
use super::*;

impl<'a> LineCheck<'_, 'a> {
    pub(super) fn cases(
        &mut self,
        proof: &mut Proof<'a>,
        scope: usize,
        visible: &[usize],
        evidence: Option<&[Witness]>,
    ) -> Result<Option<Origin<'a>>> {
        let Formula::Or(parts) = self.reason else {
            return Ok(None);
        };
        let label = match &self.citation {
            Citation::Rule(_) => return Ok(None),
            Citation::Local => self.reason.to_string(),
        };
        let formulas: Vec<_> = visible.iter().map(|&i| &proof.facts[i].formula).collect();
        let supplied = evidence.is_some();
        let Some(result) = wide::coverage(
            &formulas,
            self.reason,
            self.target,
            supplied,
            &mut self.budget,
        ) else {
            return fail("unsupported", self.span.clone(), super::LIMIT);
        };
        let wide::Coverage::Exhaustive { cited, arms } = result else {
            self.failure.get_or_insert_with(|| {
                format!(
                    "Could not establish that {label} covers every case here. \
                         Prove the disjunction first or split the proof explicitly."
                )
            });
            return Ok(None);
        };
        let witnesses = evidence.map_or_else(
            || rows(&cited.iter().map(|&i| visible[i]).collect::<Vec<_>>()),
            <[Witness]>::to_vec,
        );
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
        for (part, arm) in parts.iter().zip(arms) {
            if let Some(group) = site.arm(part, arm, visible)? {
                groups.push(group);
            } else {
                let mut message = format!(
                    "The cases cover all possibilities. Still need {} under {part}.",
                    self.target
                );
                if matches!(self.target, Formula::False) {
                    message.push_str(
                        " To derive false, the conflicting facts must be available in one scope.",
                    );
                }
                self.failure = Some(message);
                return Ok(None);
            }
        }
        Ok(Some(site.selected("cover", label, groups)))
    }
}

impl<'a> Site<'_, 'a> {
    fn arm(
        &mut self,
        part: &Formula<'a>,
        cells: Option<Vec<usize>>,
        visible: &[usize],
    ) -> Result<Option<Vec<Witness>>> {
        if let Some(ids) = cells {
            return Ok(Some(rows(
                &ids.into_iter().map(|i| visible[i]).collect::<Vec<_>>(),
            )));
        }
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
