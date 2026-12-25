//! R-STEPS-33. [Gentzen1935I] §II.2.21. The end of a case, and what is said
//! when the cases of a claim do not cover everything.
use super::gap::{Gap, Search};
use super::judge::LINE;
use super::*;
use crate::core::{Core, Line, Reason};
use crate::key::Key;

impl<'a> Proof<'a> {
    /// At the brace of a case its claim must follow from the rows there, as
    /// a goal must at `close`. A row says so if no line did.
    pub(crate) fn end_case(&mut self, claim: &Formula<'a>, brace: &Span) -> Result<()> {
        #[cfg(test)]
        crate::core::deaf::step("case");
        let scope = self.active;
        let mut work = LINE;
        let end = self.facts.len();
        let found = self.with_core(|proof, core| proof.met(core, (scope, claim), end, &mut work));
        self.charge(LINE - work, brace)?;
        let found = found.map_err(|mut error| {
            error.span = brace.clone();
            error
        })?;
        let Some((mut rows, approval)) = found else {
            let arm = self.scopes[scope].arm.as_ref().expect("a case");
            return fail(
                "open",
                arm.heading_span.clone(),
                format!("Still need {claim} under {}", arm.heading),
            );
        };
        if self.row_for(scope, &Key::of(claim), brace)?.is_some() {
            return Ok(());
        }
        self.shorten(&mut rows, claim);
        let origin = Origin::Selected {
            reading: "case_end",
            citation: "the end of the case".to_owned(),
            cited: vec![],
            partners: rows.into_iter().map(|row| vec![row]).collect(),
            approval,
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

    /// Name a situation that no case covers. The search is for the message
    /// only. Nothing is accepted because of it.
    pub(crate) fn missing_case(
        &mut self,
        parent: usize,
        cases: &Formula<'a>,
        word: Span,
        mut error: crate::Diagnostic,
    ) -> crate::Diagnostic {
        if error.status != "open" {
            return error;
        }
        let complete = self.with_core(|proof, core| {
            let line = Line {
                claim: cases,
                reason: Reason::Local(cases),
                floor: 0,
                usable: &|row, scope| proof.usable(row, scope),
            };
            core.holds(parent, line, false, &mut LINE.clone())
        });
        if !matches!(complete, Ok(None)) {
            return error;
        }
        let rows = self.facts.iter().enumerate();
        let rows = rows.filter(|(id, _)| self.usable(*id, parent));
        let rows: Vec<_> = rows.map(|(_, fact)| &fact.formula).collect();
        error.span = word;
        error.message = match Search::new(&rows, cases).run() {
            Gap::Found(gap) => {
                let gap: Vec<_> = gap.iter().map(Formula::to_string).collect();
                format!(
                    "The cases do not cover everything. Missing: {}",
                    gap.join(", ")
                )
            }
            Gap::Nothing(letters) => match question(&rows, cases, letters) {
                Some(ask) => format!(
                    "The cases cover everything, but seeing it takes a question. \
                     Add `{ask} {{ }}` and `else {{ }}`."
                ),
                None => "The cases cover everything, but forcing does not show it. \
                         First state an `or` that says so."
                    .to_owned(),
            },
            Gap::Unknown => "Forcing does not show that the cases cover everything. \
                             Add `else`, or first state an `or` that covers the rest."
                .to_owned(),
        };
        error
    }
}

// A letter of the rows whose two answers each make the cases complete.
fn question<'a>(
    rows: &[&Formula<'a>],
    cases: &Formula<'a>,
    letters: Vec<Formula<'a>>,
) -> Option<Formula<'a>> {
    let settles = |answer: &Formula<'a>| {
        let premises: Vec<_> = rows.iter().copied().chain([answer]).collect();
        Core::follows(&premises, cases, &mut LINE.clone()).unwrap_or(false)
    };
    let mut letters = letters.into_iter().take(32);
    letters.find(|letter| settles(letter) && settles(&Formula::Not(Box::new(letter.clone()))))
}
