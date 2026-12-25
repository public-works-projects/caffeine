//! R-STEPS-33. [Gentzen1935I] §II.2.21. The end of a case.
use super::judge::LINE;
use super::*;
use crate::core::Core;
use crate::key::Key;

impl<'a> Proof<'a> {
    /// At the brace of a case its claim must follow from the rows there, as
    /// a goal must at `close`. A row says so if no line did.
    pub(crate) fn end_case(&mut self, claim: &Formula<'a>, brace: &Span) -> Result<()> {
        let scope = self.active;
        if self.row_for(scope, &Key::of(claim), brace)?.is_some() {
            return Ok(());
        }
        let mut work = LINE;
        let end = self.facts.len();
        let found =
            self.with_core(|proof, core| proof.goal_support(core, (scope, claim), end, &mut work));
        self.charge(LINE - work, brace)?;
        let found = found.map_err(|mut error| {
            error.span = brace.clone();
            error
        })?;
        let Some(mut rows) = found else {
            let arm = self.scopes[scope].arm.as_ref().expect("a case");
            return fail(
                "open",
                arm.heading_span.clone(),
                format!("Still need {claim} under {}", arm.heading),
            );
        };
        self.shorten(&mut rows, claim);
        let origin = Origin::Selected {
            reading: "case_end",
            premise_rebinding: None,
            citation: "the end of the case".to_owned(),
            cited: vec![],
            partners: rows.into_iter().map(|row| vec![row]).collect(),
        };
        self.atomic(brace, |proof| {
            proof.record(scope, claim.clone(), origin, brace)
        })
    }

    // Forcing starts outside, so it can take the long way round.
    fn shorten(&self, rows: &mut Vec<Witness>, claim: &Formula<'a>) {
        if rows.iter().any(|row| !row.under.is_empty()) {
            return;
        }
        let mut work = LINE;
        let mut next = 0;
        while let Some(row) = rows.get(next).cloned() {
            rows.remove(next);
            let left: Vec<_> = rows.iter().map(|w| &self.facts[w.id].formula).collect();
            if !Core::follows(&left, claim, &mut work).unwrap_or(false) {
                rows.insert(next, row);
                next += 1;
            }
        }
    }
}
