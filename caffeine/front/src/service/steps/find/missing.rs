//! What the author's page leaves out: whole cases of `cases { .. }`,
//! and the other side of an `assume` that nothing discharges.
use super::Site;
use super::form::{F, FALSE, Forms, T};
use super::gaps::{Gap, Gaps, Halt, Result, Said, Start, Supposed, Target, forms_of};
use super::page::{Arm, Row, Word, raised, walk};
use caffeine_steps::inspection::{Body, Formula, Item};
use std::ops::Range;

/// Cases with a name of their own. What is left then is one `else`.
const NAMED: usize = 8;

/// A block of the page, and where more of it can go.
#[derive(Clone)]
pub(super) struct Place {
    pub span: Range<usize>,
    /// Where another case goes, if one can.
    pub slot: Option<usize>,
    /// Where its `else` goes, if it is to have one.
    pub other: Option<usize>,
    /// What a `match` looks at.
    pub values: Vec<T>,
}

pub(super) struct Lacking {
    pub place: Place,
    pub headings: Vec<F>,
    /// The denial of each condition above.
    pub failed: Vec<Supposed>,
    /// How many of the rows are from outside the block.
    pub outer: usize,
}

fn lone<'b, 'a>(body: &'b Body<'a>, visit: &mut impl FnMut(&'b Formula<'a>)) {
    for item in &body.items {
        if let Item::Block { arms, other, .. } = item {
            if let (Some(_), Some(guard)) = (other, &arms[0].guard) {
                visit(guard);
            }
            for arm in arms {
                lone(&arm.body, visit);
            }
        }
    }
}

/// Whether the cases of a block leave nothing out.
pub(super) enum Whole {
    No,
    Written,
    /// They do with the new ones.
    Added,
}

/// What every arm of a block says. One that ends in `false` agrees with
/// the others, and where all do, `false` is what they share.
#[derive(Default)]
pub(super) struct Common {
    shared: Option<Vec<F>>,
}

impl Common {
    pub fn arm(&mut self, forms: &Forms, said: impl Iterator<Item = F>, guards: &[Supposed]) {
        let mut said: Vec<_> = said.collect();
        if said.contains(&FALSE) {
            return;
        }
        said.extend(forms_of(guards));
        // An "and" is also had part by part.
        let parts = said.iter().flat_map(|&f| forms.parts(f).to_vec());
        said = said.iter().copied().chain(parts).collect();
        self.shared = Some(match self.shared.take() {
            None => said,
            Some(old) => {
                let there = |&f: &F| said.iter().any(|&g| forms.same(f, g));
                old.into_iter().filter(there).collect()
            }
        });
    }

    pub fn shared(self) -> Vec<F> {
        self.shared.unwrap_or_else(|| vec![FALSE])
    }
}

impl<'a> Gaps<'_, '_, 'a> {
    /// Add the cases that the headings leave out. Each is named by what
    /// holds there, or is the `else` where no name helps. Say whether
    /// nothing is left out then, so that the block lifts what is shared.
    pub(super) fn add_cases(
        &mut self,
        mut block: Lacking,
        said: &[Said<'a>],
        assumed: &[Supposed],
        aim: &Target,
    ) -> Result<Whole> {
        if !block.place.values.is_empty() {
            return self.add_forms(&block, said, assumed, aim);
        }
        if let (Some(end), true) = (block.place.other, self.start != Start::Aside) {
            return self.add_other(end, &block, said, assumed, aim);
        }
        let (had, _) = self.visible(&said[..block.outer], &forms_of(assumed));
        let mut known = forms_of(assumed);
        known.extend(had.iter().map(|had| had.form));
        let slot = block.place.slot.filter(|_| self.start != Start::Aside);
        let Some(slot) = slot else {
            let whole = self.left_out(&known, &block.headings).is_none();
            return Ok(match whole && block.headings.len() > 1 {
                true => Whole::Written,
                false => Whole::No,
            });
        };
        if self.states_or(&block, said, assumed)? {
            return Ok(Whole::Written);
        }
        let mut rows = vec![];
        while let Some(mut there) = self.left_out(&known, &block.headings) {
            there.retain(|&f| !self.asker.forms.same(f, aim.form));
            let mut arm = None;
            if !there.is_empty() && rows.len() < NAMED {
                arm = match self.new_case(&[], Some(there), said, assumed, aim) {
                    Err(Halt::Open(_)) => None,
                    other => Some(other?),
                };
            }
            let arm = match arm {
                Some(arm) => arm,
                None => match self.new_case(&block.failed, None, said, assumed, aim) {
                    // A block that leaves cases out is no mistake.
                    Err(Halt::Open(_)) => return Ok(Whole::No),
                    other => other?,
                },
            };
            let last = arm.word == Word::Else;
            block.headings.push(arm.guard);
            block.failed.push(Supposed {
                form: self.asker.forms.denied(arm.guard),
                span: aim.span.clone(),
            });
            let arms = match last {
                true => raised(&self.asker.forms, arm, aim.form),
                false => vec![arm],
            };
            rows.extend(arms.into_iter().map(Row::Case));
            if last {
                break;
            }
        }
        let added = !rows.is_empty();
        if added {
            self.gap(slot, rows);
        }
        // A block of one case lifts nothing.
        Ok(match block.headings.len() > 1 {
            true if added => Whole::Added,
            true => Whole::Written,
            false => Whole::No,
        })
    }

    /// Add the forms that no heading of a `match` names. Where a heading
    /// asks for more than a form, the checker says what is left out.
    fn add_forms(
        &mut self,
        block: &Lacking,
        said: &[Said<'a>],
        assumed: &[Supposed],
        aim: &Target,
    ) -> Result<Whole> {
        let forms = &self.asker.forms;
        let named = |&f: &F| forms.test(f).is_some();
        let (Some(slot), [value]) = (block.place.slot, &block.place.values[..]) else {
            return Ok(Whole::Written);
        };
        if self.start == Start::Aside || !block.headings.iter().all(named) {
            return Ok(Whole::Written);
        }
        let (had, _) = self.visible(&said[..block.outer], &forms_of(assumed));
        let gone = |f| {
            let mut had = had.iter().map(|had| had.form);
            had.any(|had| forms.same(had, forms.not(f)))
        };
        let mut left = forms.tests(*value);
        left.retain(|&f| !block.headings.iter().any(|&g| forms.same(f, g)) && !gone(f));
        let mut rows = vec![];
        for form in left {
            let arm = match self.new_case(&[], Some(vec![form]), said, assumed, aim) {
                Err(Halt::Open(_)) => return Ok(Whole::No),
                arm => arm?,
            };
            let word = Word::Form;
            rows.push(Row::Case(Arm { word, ..arm }));
        }
        if rows.is_empty() {
            return Ok(Whole::Written);
        }
        self.gap(slot, rows);
        Ok(Whole::Added)
    }

    /// The cases may be all there are, by an "or" that the page has yet to
    /// say. Then it goes before them.
    fn states_or(
        &mut self,
        block: &Lacking,
        said: &[Said<'a>],
        assumed: &[Supposed],
    ) -> Result<bool> {
        let forms = &self.asker.forms;
        let or = forms.any(&block.headings);
        let (had, known) = self.visible(&said[..block.outer], &forms_of(assumed));
        let there = [forms_of(assumed), had.iter().map(|had| had.form).collect()].concat();
        if block.headings.len() < 2 || forms.counter(&there, or).is_none() {
            return Ok(false);
        }
        let site = Site {
            goal: Some(or),
            had,
            assumed: forms_of(assumed),
            suppose: Some(vec![]),
            unsplit: true,
            ..Site::default()
        };
        let known = self.known(assumed, known);
        let target = Target {
            form: or,
            span: block.place.span.clone(),
        };
        let rows = match self.solve(&site, Some((&known, &target))) {
            Err(Halt::Open(_)) => return Ok(false),
            rows => rows?,
        };
        let plain = rows.iter().all(|row| row.line().is_some());
        if plain {
            self.gap(block.place.span.start, rows);
        }
        Ok(plain)
    }

    fn add_other(
        &mut self,
        end: usize,
        block: &Lacking,
        said: &[Said<'a>],
        assumed: &[Supposed],
        aim: &Target,
    ) -> Result<Whole> {
        match self.new_case(&block.failed, None, said, assumed, aim) {
            Err(Halt::Open(_)) => Ok(Whole::No),
            arm => {
                let (rows, other) = (vec![Row::Case(arm?)], true);
                let names = self.names.clone();
                self.found.push(Gap {
                    end,
                    rows,
                    other,
                    names,
                });
                Ok(Whole::Added)
            }
        }
    }

    fn left_out(&self, known: &[F], headings: &[F]) -> Option<Vec<F>> {
        let forms = &self.asker.forms;
        forms.counter(known, forms.any(headings))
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

    /// Whether new blocks split on what a lone `if` of the page has asked.
    pub(super) fn asks_again(&self, found: &[Gap]) -> bool {
        let forms = &self.asker.forms;
        let mut asked = vec![];
        lone(&self.asker.scope.body, &mut |guard| {
            asked.push(forms.key(forms.read(guard)).abs());
        });
        let mut again = false;
        for gap in found {
            walk(&gap.rows, &mut |row| {
                if let Row::Block(block) = row {
                    let mut guards = block.arms.iter().map(|arm| forms.key(arm.guard).abs());
                    again |= guards.any(|key| asked.contains(&key));
                }
            });
        }
        again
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
