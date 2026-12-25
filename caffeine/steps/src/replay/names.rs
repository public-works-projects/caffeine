//! The names that the headings of a `match` give. A row outside a branch is
//! shown without them. In a proof line a part that may not be there does no
//! harm, since nothing is known about it. So it only gets a note.
use super::*;
use crate::core::{Line, Reason};

impl<'a> Proof<'a> {
    /// Whether a short name means something at this scope. No name can be
    /// given twice on one path.
    pub(crate) fn sees(&self, scope: usize) -> impl Fn(&str) -> bool {
        let here = self.names.iter();
        let here = here.filter(move |(at, _)| self.ancestor(*at, scope));
        let here: BTreeSet<_> = here.flat_map(|(_, names)| names.iter().copied()).collect();
        move |name| here.contains(name)
    }

    /// The formula as it reads at this scope.
    pub(super) fn outside(&self, scope: usize, formula: &Formula<'a>) -> Formula<'a> {
        match self.names.is_empty() {
            true => formula.clone(),
            false => formula.long(&self.sees(scope)),
        }
    }

    // The parts on a line that the line itself does not allow.
    pub(super) fn unsure(
        &self,
        book: &Book<'a>,
        formula: &Formula<'a>,
        reason: &Formula<'a>,
    ) -> Vec<Need<'a>> {
        if self.forms.is_empty() {
            return vec![];
        }
        let guard = Guard {
            signature: &book.signature,
            locals: &book.specs[self.name].params,
        };
        let mut needs = guard.needs(formula);
        if let Formula::Atomic(Atom::Predicate(rule)) = reason {
            for arg in rule.args.iter().flatten() {
                guard.parts(arg, &mut needs);
            }
        }
        needs
    }

    /// Ask the rows whether those parts are there, where the line is written
    /// and not where its fact ends up.
    pub(super) fn note_unsure(&mut self, needs: Vec<Need<'a>>, first: usize) {
        let mut rows = first..self.facts.len();
        let Some(row) = rows.find(|&row| self.facts[row].written()) else {
            return;
        };
        let leaves = self.leaves();
        let mut asked = BTreeSet::new();
        for need in needs {
            if !asked.insert((need.part, need.value.clone())) {
                continue;
            }
            let has = need.has.iter().filter_map(|form| self.forms.named(form));
            let mut has: Vec<_> = has.map(|form| Forms::test(form, &need.value)).collect();
            let claim = match has.len() {
                1 => has.remove(0),
                _ => Formula::Or(has),
            };
            for &scope in &leaves {
                // The note spends work of its own, never that of the lines.
                let before = self.lifting.min(judge::LINE);
                let mut work = before;
                let held = self.with_core(|proof, core| {
                    let line = Line {
                        claim: &claim,
                        reason: Reason::Local(&claim),
                        floor: 0,
                        usable: &|row, at| proof.usable(row, at),
                    };
                    core.holds(scope, line, false, &mut work)
                });
                self.lifting -= before - work;
                if matches!(held, Ok(None)) {
                    let (part, value) = (need.part, &need.value);
                    let message = format!(
                        "`{}` is not known here, so `{part}({value})` could be anything",
                        need.tests()
                    );
                    self.facts[row].notices.push(Notice::Unsure(message));
                    break;
                }
            }
        }
    }
}
