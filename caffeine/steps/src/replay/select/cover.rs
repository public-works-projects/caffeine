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
            Citation::Lem(label) => label.clone(),
        };
        let formulas: Vec<_> = visible.iter().map(|&i| &proof.facts[i].formula).collect();
        let supplied = evidence.is_some() || matches!(self.citation, Citation::Lem(_));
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
            if let Some(ids) = arm {
                groups.push(rows(
                    &ids.into_iter().map(|i| visible[i]).collect::<Vec<_>>(),
                ));
            } else if let Some(mut child) = site.cover(std::slice::from_ref(part))? {
                groups.append(&mut child);
            } else {
                self.failure = Some(format!(
                    "The cases cover all possibilities. Still need {} under {part}.",
                    self.target
                ));
                return Ok(None);
            }
        }
        Ok(Some(site.selected("cover", label, groups)))
    }
}
