//! What the author's page leaves out: whole cases of `F by cases { .. }`,
//! and the other side of an `assume` that nothing discharges.
use super::form::F;
use super::gaps::{Gap, Gaps, Halt, Result, Said, Supposed, Target, forms_of};
use super::page::{Arm, Row, Word, raised};
use caffeine_steps::inspection::Item;

/// Cases with a name of their own. What is left then is one `else`.
const NAMED: usize = 8;

pub(super) struct Lacking {
    /// Where another case goes.
    pub slot: usize,
    pub headings: Vec<F>,
    /// The denial of each condition above.
    pub failed: Vec<Supposed>,
    /// How many of the rows are from outside the block.
    pub outer: usize,
}

impl<'a> Gaps<'_, '_, 'a> {
    /// Add the cases that the headings leave out. Each is named by what
    /// holds there, or is the `else` where no name helps.
    pub(super) fn add_cases(
        &mut self,
        mut block: Lacking,
        said: &[Said<'a>],
        assumed: &[Supposed],
        aim: &Target,
    ) -> Result<()> {
        let (had, _) = self.visible(&said[..block.outer], &forms_of(assumed));
        let mut known = forms_of(assumed);
        known.extend(had.iter().map(|had| had.form));
        let mut rows = vec![];
        while let Some(mut there) = self.left_out(&known, &block.headings) {
            there.retain(|&f| !self.asker.forms.same(f, aim.form));
            let mut arm = None;
            if !there.is_empty() && rows.len() < NAMED && !self.after_if(block.slot) {
                arm = match self.new_case(&[], Some(there), said, assumed, aim) {
                    Err(Halt::Open(_)) => None,
                    other => Some(other?),
                };
            }
            let arm = match arm {
                Some(arm) => arm,
                None => self.new_case(&block.failed, None, said, assumed, aim)?,
            };
            let last = arm.word == Word::Else;
            block.headings.push(arm.guard);
            block.failed.push(Supposed {
                form: self.asker.forms.denied(arm.guard),
                span: aim.span.clone(),
            });
            let goal = aim.form;
            // After the brace of an `if` there is room for one arm.
            let arms = match last && !self.after_if(block.slot) {
                true => raised(&self.asker.forms, arm, goal),
                false => vec![arm],
            };
            rows.extend(arms.into_iter().map(|arm| Row::Case { arm, goal }));
            if last {
                break;
            }
        }
        if !rows.is_empty() {
            let end = block.slot;
            self.found.push(Gap { end, rows });
        }
        Ok(())
    }

    fn left_out(&self, known: &[F], headings: &[F]) -> Option<Vec<F>> {
        let forms = &self.asker.forms;
        forms.counter(known, forms.any(headings))
    }

    /// `F by if A { .. }` takes an `else` and nothing more.
    fn after_if(&self, slot: usize) -> bool {
        !self.asker.source[slot..].starts_with('}')
    }

    fn new_case(
        &mut self,
        failed: &[Supposed],
        there: Option<Vec<F>>,
        said: &[Said<'a>],
        assumed: &[Supposed],
        aim: &Target,
    ) -> Result<Arm> {
        let word = match there {
            Some(_) => Word::Below,
            None => Word::Else,
        };
        let mut guards = failed.to_vec();
        guards.extend(there.into_iter().flatten().map(|form| Supposed {
            form,
            span: aim.span.clone(),
        }));
        let guard = self.asker.forms.all(&forms_of(&guards));
        let here = [assumed, &guards].concat();
        let rows = self.inside(said, &here, aim, guard)?;
        Ok(Arm { guard, word, rows })
    }

    /// Lines and blocks after an open `assume S` hold only under S. Without
    /// a line that denies S, the other case is never looked at.
    pub(super) fn open_case(&self) -> Option<String> {
        let forms = &self.asker.forms;
        let body = &self.asker.scope.body;
        let leaves = self.leaves();
        let lines = body.items.iter().filter_map(|item| match item {
            Item::Line { formula, .. } => Some(forms.read(formula)),
            _ => None,
        });
        let said = self.parts_of(&lines.collect::<Vec<_>>());
        let mut foreign = self.opened(body);
        foreign.retain(|s| {
            let denied = -forms.key(s.form);
            let part = |(heads, goal): &(Vec<F>, F)| {
                forms.key(*goal) == denied || heads.iter().any(|&f| forms.same(f, s.form))
            };
            !leaves.iter().any(part)
        });
        let open = |s: &&Supposed| !said.contains(&-forms.key(s.form));
        let Some(form) = foreign.iter().rfind(open).map(|s| s.form) else {
            let supposed = forms.show(foreign.last()?.form);
            return Some(format!(
                "What is left needs cases, and cases written here stand under \
                 `assume {supposed}`."
            ));
        };
        let (supposed, other) = (forms.show(form), forms.show(forms.denied(form)));
        Some(format!(
            "The lines after `assume {supposed}` hold only under it. \
             This assume leaves the case {other} open."
        ))
    }
}
