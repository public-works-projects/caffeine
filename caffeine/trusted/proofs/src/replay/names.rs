//! The names that the headings of a `match` give. A row outside a branch is
//! shown without them. In a proof line a part that may not be there does no
//! harm, since nothing is known about it. So it only gets a note.
use super::*;
use caffeine_propagator::{Line, Reason};

impl<'a> Proof<'a> {
    /// Whether a short name means something at this scope. No name can be
    /// given twice on one path.
    pub fn sees(&self, scope: usize) -> impl Fn(&str) -> bool {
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

    /// `let m = v`: the name counts at this place and inwards. Later lines do
    /// not ask whether the parts in v are there, so this one does.
    pub fn short(
        &mut self,
        book: &Book<'a>,
        value: &Term<'a, Word<'a>>,
        span: &Span,
    ) -> Result<()> {
        let name = value.short.expect("a name");
        let long = value.long(&|short| short != name);
        let locals = &book.specs[self.name].params;
        let (long, kind) = book.signature.sort_of(&long, locals, span)?;
        if kind.is_none() {
            let message = format!("`let` gives a name to a value, and `{long}` is a claim");
            return fail("invalid", span.clone(), message);
        }
        let guard = Guard {
            signature: &book.signature,
        };
        let mut needs = vec![];
        guard.parts(&long, &mut needs);
        let leaves = self.leaves();
        for need in &needs {
            if let Some(message) = self.lacks(need, &leaves) {
                return fail("open", span.clone(), message);
            }
        }
        self.names.push((self.active, vec![name]));
        Ok(())
    }

    // The parts on a line that the line itself does not allow.
    pub(super) fn unsure(
        &self,
        book: &Book<'a>,
        formula: &Formula<'a>,
        reason: &Formula<'a, Word<'a>>,
    ) -> Vec<Need<'a>> {
        if self.forms.is_empty() {
            return vec![];
        }
        let locals = &book.specs[self.name].params;
        let guard = Guard {
            signature: &book.signature,
        };
        let mut needs = guard.needs(formula);
        if let Formula::Atomic(Atom::Predicate(rule)) = reason {
            for arg in rule.args.iter().flatten() {
                // One whose types do not fit is refused below.
                if let Ok((arg, _)) = book.signature.sort_of(arg, locals, &(0..0)) {
                    guard.parts(&arg, &mut needs);
                }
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
            if let Some(message) = self.lacks(&need, &leaves) {
                self.facts[row].notices.push(Notice::Unsure(message));
            }
        }
    }

    // Whether such a part may be missing on one of these paths, and why. The
    // question costs the proof nothing, for a `let` as for a line. Otherwise a
    // proof could be too long only because it uses a short name. It only finds
    // slips, so no answer is as good as none.
    fn lacks(&mut self, need: &Need<'a>, leaves: &[usize]) -> Option<String> {
        std::mem::swap(&mut self.work, &mut self.telling);
        let lacks = self.asked_for(need, leaves);
        std::mem::swap(&mut self.work, &mut self.telling);
        lacks
    }

    fn asked_for(&mut self, need: &Need<'a>, leaves: &[usize]) -> Option<String> {
        let has = need.has.iter().filter_map(|form| self.forms.named(form));
        let mut has: Vec<_> = has.map(|form| Forms::test(form, &need.value)).collect();
        let claim = match has.len() {
            1 => has.remove(0),
            _ => Formula::Or(has),
        };
        for &scope in leaves {
            let before = self.work.min(judge::LINE);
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
            self.work = self.work.saturating_sub(before - work);
            if matches!(held, Ok(None)) {
                let (part, value) = (need.part, &need.value);
                return Some(format!(
                    "`{}` is not known here, so `{part}({value})` could be anything",
                    need.tests()
                ));
            }
        }
        None
    }
}
