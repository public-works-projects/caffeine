//! Read the page from the top. Every arm is completed where it stands, and
//! what a finished arm gives is had after its block.
use super::form::{F, FALSE, Node};
use super::gaps::{Gap, Gaps, Result, Said, Supposed, Target, forms_of};
use super::missing::Lacking;
use super::page::{Kind, Row};
use super::{Had, Site, key::Key};
use caffeine_steps::inspection::{Arm, Body, Formula, Item};
use std::ops::Range;

impl<'q, 'a> Gaps<'_, 'q, 'a> {
    /// Complete the arms of every block here. The result is all that this
    /// level says, with what its arms give.
    pub(super) fn arms_first(
        &mut self,
        body: &'q Body<'a>,
        outer: &[Said<'a>],
        assumed: &[Supposed],
        target: Option<&Target>,
    ) -> Result<Vec<Said<'a>>> {
        let mut said = outer.to_vec();
        let mut flat: Vec<Supposed> = vec![];
        for (i, item) in body.items.iter().enumerate() {
            match item {
                Item::Line {
                    formula,
                    whole,
                    span,
                    ..
                } => said.push(Said {
                    form: self.asker.forms.read(formula),
                    whole: *whole,
                    arm: false,
                    free: false,
                    under: forms_of(&flat),
                    span: span.clone(),
                    written: Some(formula.clone()),
                }),
                Item::Lifted { formula, span } => said.push(Said {
                    form: self.asker.forms.read(formula),
                    whole: false,
                    arm: false,
                    free: true,
                    under: vec![],
                    span: span.clone(),
                    written: Some(formula.clone()),
                }),
                Item::Assume { formula, span } => flat.push(Supposed {
                    form: self.asker.forms.read(formula),
                    span: span.clone(),
                }),
                Item::Block {
                    arms,
                    claimed,
                    slot,
                    span,
                } => {
                    let here = [assumed, &flat].concat();
                    let mut aim = self.aim(body, i, arms, &flat, target);
                    aim.0.early = *claimed;
                    let slot = slot.filter(|_| *claimed);
                    let place = (span, slot);
                    let new = self.block(arms, place, &said, &here, forms_of(&flat), aim)?;
                    said.extend(new);
                }
            }
        }
        Ok(said)
    }

    /// What the arms of a block are for, and whether the page says so.
    fn aim(
        &self,
        body: &Body<'a>,
        at: usize,
        arms: &[Arm<'a>],
        flat: &[Supposed],
        target: Option<&Target>,
    ) -> (Target, bool) {
        let forms = &self.asker.forms;
        let read = |formula: &Formula<'a>, span: &Range<usize>| Target {
            form: forms.read(formula),
            span: span.clone(),
            early: false,
        };
        if let Some(Item::Line { formula, span, .. }) = body.items.get(at + 1) {
            return (read(formula, span), true);
        }
        let lines = |arm: &Arm<'a>| -> Vec<Target> {
            let lines = arm.body.items.iter().filter_map(|item| match item {
                Item::Line { formula, span, .. } => Some(read(formula, span)),
                _ => None,
            });
            lines.collect()
        };
        // Finished arms stop at the goal or at a fact to share.
        let done: Vec<_> = arms.iter().map(lines).collect();
        let done = done
            .iter()
            .filter(|lines| lines.last().is_some_and(|t| t.form != FALSE));
        let done: Vec<_> = done.collect();
        let goal = target
            .cloned()
            .unwrap_or_else(|| self.under(&forms_of(flat)));
        let reached = done
            .iter()
            .copied()
            .flatten()
            .any(|t| forms.same(t.form, goal.form));
        let last = done.first().and_then(|lines| lines.last());
        if let Some(last) = last.filter(|_| arms.len() > 1 && !reached) {
            return (last.clone(), true);
        }
        let same = last.is_some_and(|t| forms.same(t.form, goal.form));
        (goal, target.is_some() || same)
    }

    /// The first leaf of the statement that these suppositions open.
    pub(super) fn under(&self, suppose: &[F]) -> Target {
        let known = self.parts_of(suppose);
        let forms = &self.asker.forms;
        let open = |(heads, _): &(Vec<F>, F)| heads.iter().all(|&f| known.contains(&forms.key(f)));
        let statement = self.statement();
        let form = self.leaves().into_iter().find(open);
        Target {
            form: form.map_or(statement.form, |(_, goal)| goal),
            span: self.asker.scope.target.conclusion_span.clone(),
            early: false,
        }
    }

    pub(super) fn parts_of(&self, suppose: &[F]) -> Vec<Key> {
        let forms = &self.asker.forms;
        let mut keys = vec![];
        for &f in suppose {
            keys.push(forms.key(f));
            keys.extend(forms.parts(f).iter().map(|&f| forms.key(f)));
        }
        keys
    }

    fn block(
        &mut self,
        arms: &'q [Arm<'a>],
        (span, slot): (&Range<usize>, Option<usize>),
        said: &[Said<'a>],
        assumed: &[Supposed],
        flat: Vec<F>,
        (aim, named): (Target, bool),
    ) -> Result<Vec<Said<'a>>> {
        let mut failed: Vec<Supposed> = vec![];
        let mut said = self.visible_said(said, &flat);
        let outer = said.len();
        let mut headings = vec![];
        for arm in arms {
            let forms = &self.asker.forms;
            let mut guards = match arm.otherwise {
                true => failed.clone(),
                false => vec![],
            };
            if let Some(guard) = &arm.guard {
                let form = forms.read(guard);
                let span = span.clone();
                failed.push(Supposed {
                    form: forms.denied(form),
                    span: span.clone(),
                });
                guards.push(Supposed { form, span });
            }
            let guard = forms.all(&forms_of(&guards));
            headings.push(guard);
            let here = [assumed, &guards].concat();
            let mut goal = match named {
                true => aim.clone(),
                false => self.under(&forms_of(&here)),
            };
            let known = self.parts_of(&forms_of(&here));
            while let Node::Implies(head, tail) = forms.node(forms.plain(goal.form)) {
                if !known.contains(&forms.key(head)) {
                    break;
                }
                goal.form = tail;
            }
            let inside = self.arm(&arm.body, &said, &here, &goal, guard)?;
            // A finished arm is had in the arms below it too.
            let gone = inside.into_iter().map(|row| Said {
                under: vec![],
                span: span.clone(),
                ..self.outside(row, guard)
            });
            said.extend(gone);
        }
        if let Some(slot) = slot {
            let block = Lacking {
                slot,
                headings,
                failed,
                outer,
            };
            self.add_cases(block, &said, assumed, &aim)?;
        }
        let mut gives = said.split_off(outer);
        for row in &mut gives {
            row.under = flat.clone();
        }
        Ok(gives)
    }

    /// What a row of a finished arm is once the arm is closed.
    fn outside(&self, row: Said<'a>, guard: F) -> Said<'a> {
        let forms = &self.asker.forms;
        let form = match row.form {
            form if row.free => form,
            FALSE => forms.denied(guard),
            form => forms.implies(guard, form),
        };
        Said {
            form,
            whole: false,
            arm: !row.free && row.form != FALSE,
            written: None,
            ..row
        }
    }

    /// The outer rows as an arm sees them, freed of the flat `assume`s
    /// that the block stands under.
    fn visible_said(&self, said: &[Said<'a>], flat: &[F]) -> Vec<Said<'a>> {
        let forms = &self.asker.forms;
        let mut rows = said.to_vec();
        for row in &mut rows {
            row.under
                .retain(|&f| !flat.iter().any(|&g| forms.same(f, g)));
        }
        rows
    }

    fn arm(
        &mut self,
        body: &'q Body<'a>,
        outer: &[Said<'a>],
        assumed: &[Supposed],
        goal: &Target,
        guard: F,
    ) -> Result<Vec<Said<'a>>> {
        let said = self.arms_first(body, outer, assumed, Some(goal))?;
        let mut own = said[outer.len()..].to_vec();
        let forms = &self.asker.forms;
        let reached = |row: &Said| row.form == FALSE || forms.same(row.form, goal.form);
        if own.iter().any(reached) {
            return Ok(own);
        }
        let assumed = [assumed, &self.opened(body)].concat();
        let (had, _) = self.visible(&said, &forms_of(&assumed));
        if goal.early && self.reached_early(&had, &own, &assumed, goal.form) {
            return Ok(own);
        }
        let rows = self.inside(&said, &assumed, goal, guard)?;
        own.extend(self.new_said(&rows, vec![]));
        self.found.push(Gap {
            end: body.end,
            rows,
        });
        Ok(own)
    }

    /// The lines that take a case with this heading to the goal.
    pub(super) fn inside(
        &mut self,
        said: &[Said<'a>],
        assumed: &[Supposed],
        goal: &Target,
        guard: F,
    ) -> Result<Vec<Row>> {
        let (had, known) = self.visible(said, &forms_of(assumed));
        let site = Site {
            goal: Some(goal.form),
            assumed: forms_of(assumed),
            guard: Some(guard),
            above: self.above(&had, goal.form),
            had,
            ..Site::default()
        };
        let known = self.known(assumed, known);
        self.solve(&site, Some((&known, goal)))
    }

    fn above(&self, had: &[Had], goal: F) -> Vec<F> {
        let forms = &self.asker.forms;
        let denials = had.iter().filter_map(|had| match forms.node(had.form) {
            Node::Implies(case, tail) if had.arm && forms.same(tail, goal) => {
                Some(forms.denied(case))
            }
            _ => None,
        });
        denials.collect()
    }

    /// Whether a row takes what this arm says to the goal. A case above
    /// that gives the goal is such a row.
    fn reached_early(&self, had: &[Had], own: &[Said], assumed: &[Supposed], goal: F) -> bool {
        let forms = &self.asker.forms;
        let own = own.iter().map(|row| row.form);
        let known = self.parts_of(&own.chain(forms_of(assumed)).collect::<Vec<_>>());
        had.iter()
            .any(|had| match forms.node(forms.plain(had.form)) {
                Node::Implies(case, tail) => {
                    let there = |&f: &F| known.contains(&forms.key(f));
                    forms.same(tail, goal) && forms.parts(case).iter().all(there)
                }
                _ => false,
            })
    }

    /// The new lines, as if they had been on the page.
    pub(super) fn new_said(&self, rows: &[Row], under: Vec<F>) -> Vec<Said<'a>> {
        let end = self.asker.scope.target.conclusion_span.clone();
        let lines = rows.iter().filter_map(Row::line);
        let lines = lines.map(|line| Said {
            form: line.form,
            whole: line.kind == Kind::Rule,
            arm: false,
            free: false,
            under: under.clone(),
            span: end.clone(),
            written: None,
        });
        lines.collect()
    }
}
