//! R-STEPS-33. [Gentzen1935I] §II.2.21, or-elimination for a whole block. At
//! its last brace a block asks the judge whether its branches cover
//! everything. If they do, each fact that every branch has becomes a row
//! outside. The judge accepts that row like any other line.
use super::gap::{Gap, Search};
use super::judge::LINE;
use super::*;
use crate::core::{ArmEvidence, Core, Line, Reason, Verdict};
use crate::key::Key;

/// What a finished block says about lifting, if there is something to say.
pub(crate) enum Note {
    /// The branches share something but do not cover everything.
    Missing(String),
    /// It took too much work.
    Unknown(String),
    /// Every branch only repeats what was known before.
    Idle,
}

impl<'a> Proof<'a> {
    /// The block closes. This refuses nothing: what cannot be lifted stays
    /// in the block, and its implications stay with it.
    pub(crate) fn finish_block(&mut self, block: usize, span: Span) {
        self.blocks[block].end = Some(span.end);
        // One branch has nothing to agree with. So a lone `if` lifts nothing.
        if self.blocks[block].branches.len() > 1 {
            // Lifting spends work of its own, never that of the lines.
            std::mem::swap(&mut self.work, &mut self.lifting);
            self.blocks[block].note = self.lift_shared(block, &span);
            std::mem::swap(&mut self.work, &mut self.lifting);
        }
    }

    fn lift_shared(&mut self, block: usize, span: &Span) -> Option<Note> {
        let parent = self.blocks[block].parent;
        let shared = self.shared(block);
        let mut new = vec![];
        for (row, _) in &shared {
            match self.outside(parent, &self.facts[*row].key.clone(), span) {
                Ok(known) => new.extend((!known).then_some(*row)),
                Err(_) => return Some(Note::Unknown(tired("what is known outside"))),
            }
        }
        if new.is_empty() {
            return self.repeats(block, span).then_some(Note::Idle);
        }
        let question = self.question(block);
        #[cfg(test)]
        crate::core::deaf::step("cover");
        match self.covers(parent, &question) {
            Ok(true) => (),
            Ok(false) => return Some(Note::Missing(self.missing(parent, &question))),
            Err(_) => {
                return Some(Note::Unknown(tired(
                    "whether the branches cover everything",
                )));
            }
        }
        let mut refused = vec![];
        for (row, groups) in shared.into_iter().filter(|(row, _)| new.contains(row)) {
            let before = self.facts.len();
            let formula = self.facts[row].formula.clone();
            let lifted = self.atomic(span, |proof| {
                proof.lift_row(block, (&formula, &groups), &question, span)
            });
            match lifted {
                Ok(()) if self.facts.len() > before => self.blocks[block].lifted.push(before),
                Ok(()) => (),
                Err(error) => refused.push(match error.status {
                    "open" => format!("Could not lift {formula}."),
                    _ => format!("Too much work to lift {formula}."),
                }),
            }
        }
        (!refused.is_empty()).then(|| Note::Unknown(refused.join(" ")))
    }

    // What the branches cover together. For headings this is their `or`. A
    // `match` will put here what its datatype says of the patterns.
    fn question(&self, block: usize) -> Formula<'a> {
        let branches = self.blocks[block].branches.iter();
        Formula::Or(branches.map(|&branch| self.path(branch)).collect())
    }

    // The rows of a branch itself: what it supposes, what that opens, and
    // its lines. A row under a further `assume` holds only there.
    fn own_rows(&self, branch: usize) -> impl Iterator<Item = (usize, &Fact<'a>)> {
        let end = self.scopes[branch].arm.as_ref().and_then(|arm| arm.end);
        let first = self.scopes[branch].assumption.expect("a branch supposes");
        let rows = self.facts.iter().enumerate();
        let rows = rows.take(end.unwrap_or(self.facts.len())).skip(first);
        rows.filter(move |(_, fact)| fact.scope == branch && !fact.conditional())
    }

    // Each fact that all branches have, with its row in each of them. The
    // row `false` agrees with everything.
    fn shared(&self, block: usize) -> Vec<(usize, Vec<usize>)> {
        let falsity = Key::of(&Formula::False);
        let rows: Vec<_> = self.blocks[block]
            .branches
            .iter()
            .map(|&branch| {
                let mut rows = BTreeMap::new();
                for (id, fact) in self.own_rows(branch) {
                    rows.entry(&fact.key).or_insert(id);
                }
                rows
            })
            .collect();
        let live = rows.iter().find(|rows| !rows.contains_key(&falsity));
        let mut wanted: Vec<_> = match live {
            Some(rows) => rows.iter().map(|(key, id)| (*id, *key)).collect(),
            None => vec![(rows[0][&falsity], &falsity)],
        };
        wanted.sort_unstable_by_key(|row| row.0);
        let shared = wanted.into_iter().filter_map(|(row, key)| {
            let groups = rows.iter().map(|rows| rows.get(&falsity).or(rows.get(key)));
            Some((row, groups.map(|id| id.copied()).collect::<Option<_>>()?))
        });
        shared.collect()
    }

    // Whether each branch has lines, and all of them say what held before.
    fn repeats(&mut self, block: usize, span: &Span) -> bool {
        let parent = self.blocks[block].parent;
        self.blocks[block]
            .branches
            .clone()
            .into_iter()
            .all(|branch| {
                let lines = self.own_rows(branch).filter(|(_, fact)| {
                    matches!(
                        fact.origin,
                        Origin::Selected { .. } | Origin::Application { .. } | Origin::Refl(_)
                    )
                });
                let lines: Vec<_> = lines.map(|(_, fact)| fact.key.clone()).collect();
                let mut known = |key| matches!(self.outside(parent, key, span), Ok(true));
                !lines.is_empty() && lines.iter().all(&mut known)
            })
    }

    // Whether a row outside says this. What a block shows as an implication
    // is not a row, also if it comes to the same.
    fn outside(&mut self, scope: usize, key: &Key<'a>, span: &Span) -> Result<bool> {
        let first = self.row_for(scope, key, span)?;
        Ok(first.is_some_and(|row| !self.facts[row].conditional()))
    }

    fn covers(&mut self, parent: usize, question: &Formula<'a>) -> Result<bool> {
        let mut work = LINE.min(self.work);
        let before = work;
        let held = self.with_core(|proof, core| {
            let line = Line {
                claim: question,
                reason: Reason::Local(question),
                floor: 0,
                usable: &|row, scope| proof.usable(row, scope),
            };
            core.holds(parent, line, false, &mut work)
        });
        self.work -= before - work;
        Ok(held.map_err(|_| self.exhausted())?.is_some())
    }

    fn lift_row(
        &mut self,
        block: usize,
        (formula, groups): (&Formula<'a>, &[usize]),
        question: &Formula<'a>,
        span: &Span,
    ) -> Result<()> {
        let parent = self.blocks[block].parent;
        // An earlier row out of this block can hold this one as its part.
        if self.outside(parent, &Key::of(formula), span)? {
            return Ok(());
        }
        #[cfg(test)]
        crate::core::deaf::step("lift");
        let mut work = LINE.min(self.work);
        let before = work;
        let reason = Reason::Block(question, block);
        let answers = self.judge(&[parent], formula, reason, &mut work);
        self.charge(before - work, span)?;
        let answer = answers.map_err(|_| self.exhausted())?.remove(0);
        let (
            Verdict::Proven {
                place,
                cited,
                approval,
                ..
            },
            Some(cover),
        ) = (&answer.verdict, &answer.cover)
        else {
            return fail("open", span.clone(), "not shown outside");
        };
        let mut partners = self.arms(*place, cover);
        for ((group, arm), &row) in partners.iter_mut().zip(&cover.arms).zip(groups) {
            if let ArmEvidence::Place(branch, _) = arm {
                *group = self.discharged(*branch, &[row]);
            }
        }
        let origin = Origin::Selected {
            reading: "lifted",
            citation: question.to_string(),
            cited: self.witnesses(*place, cited),
            partners,
            approval: *approval,
        };
        self.record(*place, formula.clone(), origin, span)
    }

    // Name a situation that no branch covers. The search is for the message
    // only. Nothing is accepted because of it.
    fn missing(&self, parent: usize, question: &Formula<'a>) -> String {
        let rows = self.facts.iter().enumerate();
        let rows = rows.filter(|(id, _)| self.usable(*id, parent));
        let rows: Vec<_> = rows.map(|(_, fact)| &fact.formula).collect();
        match Search::new(&rows, question).run() {
            Gap::Found(gap) => {
                let gap: Vec<_> = gap.iter().map(Formula::to_string).collect();
                format!("Nothing is lifted. Missing: {}", gap.join(", "))
            }
            Gap::Nothing(letters) => {
                let first = match asked(&rows, question, letters) {
                    Some(letter) => format!(
                        "write `if {letter} {{ {question} by {letter} }} \
                         else {{ {question} by not {letter} }}`"
                    ),
                    None => "state an `or` that says so".to_owned(),
                };
                format!(
                    "Nothing is lifted. The branches cover everything, but forcing \
                     does not show it. First {first}."
                )
            }
            Gap::Unknown => "Nothing is lifted. Forcing does not show that the branches \
                             cover everything. Add `else`, or first state an `or` that \
                             covers the rest."
                .to_owned(),
        }
    }
}

fn tired(what: &str) -> String {
    format!("Nothing is lifted. It took too much work to see {what}.")
}

// A letter of the rows whose two answers each make the branches complete.
fn asked<'a>(
    rows: &[&Formula<'a>],
    question: &Formula<'a>,
    letters: Vec<Formula<'a>>,
) -> Option<Formula<'a>> {
    let settles = |answer: &Formula<'a>| {
        let premises: Vec<_> = rows.iter().copied().chain([answer]).collect();
        Core::follows(&premises, question, &mut LINE.clone()).unwrap_or(false)
    };
    let mut letters = letters.into_iter().take(32);
    letters.find(|letter| settles(letter) && settles(&Formula::Not(Box::new(letter.clone()))))
}
