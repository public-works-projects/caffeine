//! Read the page from the top. Every arm is completed where it stands, and
//! what a finished arm gives is had after its block.
use super::form::{F, FALSE, Node};
use super::gaps::{Gaps, Halt, Result, Said, Supposed, Target, forms_of};
use super::missing::{Common, Lacking, Place, Whole};
use super::page::{Kind, Row};
use super::{Had, Site, key::Key};
use caffeine_view::inspection::{Arm, Body, Formula, Item, Word};
use std::ops::Range;

type Aim = (Target, bool);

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
        // Only the proof itself has no target.
        let mut before = match target {
            None => self.before(),
            Some(_) => vec![],
        };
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
                    slot,
                    other,
                    values,
                    span,
                } => {
                    if !before.is_empty() {
                        let rows = before.iter().map(|s| Row::Assume {
                            form: s.form,
                            hidden: false,
                        });
                        self.gap(span.start, rows.collect());
                        flat.append(&mut before);
                    }
                    let here = [assumed, &flat].concat();
                    let (aim, other_aim) = self.aims(body, i, arms, &flat, target);
                    let forms = &self.asker.forms;
                    let values = values.iter().map(|value| forms.term(value)).collect();
                    let place = Place {
                        span: span.clone(),
                        slot: *slot,
                        other: *other,
                        values,
                    };
                    let found = self.found.len();
                    let mut new = self.block(arms, &place, &said, &here, forms_of(&flat), aim);
                    if let (Err(Halt::Open(_)), Some(aim)) = (&new, other_aim) {
                        self.found.truncate(found);
                        new = self.block(arms, &place, &said, &here, forms_of(&flat), aim);
                    }
                    said.extend(new?);
                }
            }
        }
        Ok(said)
    }

    /// What the arms of a block are for, and whether the page says so.
    /// The second is for when the first was a guess that does not work out.
    fn aims(
        &self,
        body: &Body<'a>,
        at: usize,
        arms: &[Arm<'a>],
        flat: &[Supposed],
        target: Option<&Target>,
    ) -> (Aim, Option<Aim>) {
        let forms = &self.asker.forms;
        let read = |formula: &Formula<'a, Word<'a>>, span: &Range<usize>| Target {
            form: forms.read(formula),
            span: span.clone(),
        };
        let lines = |arm: &Arm<'a>| -> Vec<Target> {
            let lines = arm.body.items.iter().filter_map(|item| match item {
                Item::Line { formula, span, .. } => Some(read(formula, span)),
                _ => None,
            });
            lines.collect()
        };
        let done: Vec<_> = arms.iter().map(lines).collect();
        if let Some(next) = self.next_use(body, at, arms) {
            let empty = done.iter().all(Vec::is_empty);
            let named = |lines: &Vec<Target>| self.covers(lines.iter().map(|t| t.form), next.form);
            if empty || done.iter().any(named) {
                return ((next, true), None);
            }
        }
        // Finished arms stop at the goal or at a fact to share.
        let done = done
            .iter()
            .filter(|lines| lines.last().is_some_and(|t| t.form != FALSE));
        let done: Vec<_> = done.collect();
        let goal = target
            .cloned()
            .unwrap_or_else(|| self.under(&forms_of(flat)));
        let reached = done
            .iter()
            .any(|lines| self.covers(lines.iter().map(|t| t.form), goal.form));
        let last = done.first().and_then(|lines| lines.last());
        let same = last.is_some_and(|t| forms.same(t.form, goal.form));
        let whole = (goal, target.is_some() || same);
        match last.filter(|_| arms.len() > 1 && !reached) {
            Some(last) => ((last.clone(), true), Some(whole)),
            None => (whole, None),
        }
    }

    /// What the line below a block takes from it: the fact it cites, or
    /// what it says itself where it cites the cases or a rule.
    fn next_use(&self, body: &Body<'a>, at: usize, arms: &[Arm<'a>]) -> Option<Target> {
        let forms = &self.asker.forms;
        let Item::Line {
            formula,
            rule,
            reason,
            span,
            ..
        } = body.items.get(at + 1)?
        else {
            return None;
        };
        let headings = arms.iter().filter_map(|arm| arm.guard.as_ref());
        let headings: Vec<_> = headings.map(|guard| forms.read(guard)).collect();
        let cited = forms.read(reason);
        let closes = rule.is_some() || matches!(forms.node(cited), Node::Or(_));
        let heading = headings.iter().any(|&f| forms.same(f, cited));
        Some(Target {
            form: match closes || heading {
                true => forms.read(formula),
                false => cited,
            },
            span: span.clone(),
        })
    }

    /// Whether these lines say a goal, as one or part by part.
    fn covers(&self, said: impl Iterator<Item = F>, goal: F) -> bool {
        let said = self.parts_of(&said.collect::<Vec<_>>());
        let forms = &self.asker.forms;
        let there = |&f: &F| said.contains(&forms.key(f));
        there(&goal) || forms.parts(goal).iter().all(there)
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
        place: &Place,
        said: &[Said<'a>],
        assumed: &[Supposed],
        flat: Vec<F>,
        (aim, named): Aim,
    ) -> Result<Vec<Said<'a>>> {
        let span = &place.span;
        let mut failed: Vec<Supposed> = vec![];
        let mut said = self.visible_said(said, &flat);
        let outer = said.len();
        let mut headings = vec![];
        let mut common = Common::default();
        let mut reached = true;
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
            let names = self.names.len();
            let new = arm.names.iter();
            let new = new.map(|(name, term)| (forms.term(term), (*name).to_owned()));
            self.names.extend(new);
            let inside = self.arm(&arm.body, &said, &here, &goal, guard);
            self.names.truncate(names);
            let inside = inside?;
            let forms = &self.asker.forms;
            reached &= self.covers(inside.iter().map(|row| row.form), aim.form);
            common.arm(forms, inside.iter().map(|row| row.form), &guards);
            // A finished arm is had in the arms below it too.
            let gone = inside.into_iter().map(|row| Said {
                under: vec![],
                span: span.clone(),
                ..self.outside(row, guard)
            });
            said.extend(gone);
        }
        let block = Lacking {
            place: Place {
                other: place.other.filter(|_| reached && self.others),
                ..place.clone()
            },
            headings,
            failed,
            outer,
        };
        let whole = self.add_cases(block, &said, assumed, &aim)?;
        let forms = &self.asker.forms;
        let goals = self.parts_of(&[aim.form]);
        // Of a new case only the goal is sure to be said.
        let lifted = |f: &F| match whole {
            Whole::No => false,
            Whole::Written => true,
            Whole::Added => goals.contains(&forms.key(*f)),
        };
        let mut gives = said.split_off(outer);
        gives.extend(common.shared().into_iter().filter(lifted).map(|form| Said {
            form,
            whole: false,
            arm: false,
            free: false,
            under: vec![],
            span: span.clone(),
            written: None,
        }));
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
        let said_so = self.covers(own.iter().map(|row| row.form), goal.form);
        if self.start.aside() || said_so || own.iter().any(|row| row.form == FALSE) {
            return Ok(own);
        }
        let assumed = [assumed, &self.opened(body)].concat();
        let rows = self.inside(&said, &assumed, goal, guard)?;
        own.extend(self.new_said(&rows, vec![]));
        self.gap(body.end, rows);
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

    /// The new lines, as if they had been on the page.
    pub(super) fn new_said(&self, rows: &[Row], under: Vec<F>) -> Vec<Said<'a>> {
        let end = self.asker.scope.target.conclusion_span.clone();
        let lines = rows.iter().filter_map(|row| Some((row, row.says()?)));
        let lines = lines.map(|(row, form)| Said {
            form,
            whole: row.line().is_some_and(|line| line.kind == Kind::Rule),
            arm: false,
            free: false,
            under: under.clone(),
            span: end.clone(),
            written: None,
        });
        lines.collect()
    }
}
