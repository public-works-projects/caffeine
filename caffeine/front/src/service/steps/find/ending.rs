//! The end of a half-written proof: each part of the goal that the page
//! does not reach yet.
use super::form::{F, FALSE};
use super::gaps::{Gap, Gaps, Result, Said, Supposed, Target, Unwind, forms_of};
use super::page::{Kind, Row};
use super::style::ORDER;
use super::{Had, Site, arranged};
use caffeine_steps::inspection::Body;

impl<'q, 'a> Gaps<'_, 'q, 'a> {
    /// The level of the proof itself: every leaf of the statement that is
    /// not there yet, first those whose suppositions are open.
    pub(super) fn outermost(&mut self, body: &'q Body<'a>, mut said: Vec<Said<'a>>) -> Result<()> {
        let mut flat = self.opened(body);
        let forms = &self.asker.forms;
        let mut leaves = self.leaves();
        let open = |f: F, flat: &[Supposed]| flat.iter().any(|s| forms.same(s.form, f));
        leaves.sort_by_key(|(heads, _)| !heads.iter().all(|&f| open(f, &flat)));
        let mut rows = vec![];
        for (heads, goal) in leaves {
            let (had, known) = self.visible(&said, &heads);
            let forms = &self.asker.forms;
            let whole = match heads.is_empty() {
                true => goal,
                false => forms.implies(forms.all(&heads), goal),
            };
            if had.iter().any(|had| forms.same(had.form, whole)) {
                continue;
            }
            let given = |s: &&Supposed| heads.iter().any(|&f| forms.same(s.form, f));
            let assumed: Vec<_> = flat.iter().filter(given).cloned().collect();
            let foreign: Vec<_> = flat.iter().filter(|s| !given(s)).cloned().collect();
            let open = |&f: &F| assumed.iter().any(|s| forms.same(s.form, f));
            let rest: Vec<_> = heads.iter().copied().filter(|f| !open(f)).collect();
            let target = Target {
                form: match rest.is_empty() {
                    true => goal,
                    false => forms.implies(forms.all(&rest), goal),
                },
                span: self.asker.scope.target.conclusion_span.clone(),
                early: false,
            };
            if self.unwind != Unwind::No && rest.is_empty() && !foreign.is_empty() {
                rows.extend(self.unwound(&said, &flat, &heads, goal)?);
                continue;
            }
            let site = Site {
                goal: Some(goal),
                had,
                assumed: forms_of(&assumed),
                suppose: Some(rest.clone()),
                ..Site::default()
            };
            let known = self.known(&assumed, known);
            let new = self.solve(&site, Some((&known, &target)))?;
            said.extend(self.new_said(&new, heads.clone()));
            if new.iter().any(|row| !matches!(row, Row::Assume { .. })) {
                rows.extend(new);
            }
            let span = target.span;
            flat.extend(rest.into_iter().map(|form| Supposed {
                form,
                span: span.clone(),
            }));
        }
        if self.unwind == Unwind::No && !self.bare {
            rows = arranged(rows, &ORDER[self.first]);
        }
        let end = body.end;
        self.found.push(Gap { end, rows });
        Ok(())
    }

    /// Lines written after an `assume` of the author's stand under it. So
    /// finish the innermost one first, then go on without it.
    fn unwound(
        &mut self,
        said: &[Said<'a>],
        flat: &[Supposed],
        heads: &[F],
        goal: F,
    ) -> Result<Vec<Row>> {
        let mut rows = vec![];
        let mut gives: Vec<Had> = vec![];
        for depth in (0..=flat.len()).rev() {
            let forms = &self.asker.forms;
            let is_head = |s: &Supposed| heads.iter().any(|&f| forms.same(f, s.form));
            if flat.get(depth).is_some_and(is_head) {
                continue;
            }
            let here = &flat[..depth];
            let denial = |s: &&Supposed| forms.key(s.form) == -forms.key(goal);
            let against = here.iter().any(|s| denial(&s));
            if against && self.unwind == Unwind::Past && depth < flat.len() {
                continue;
            }
            let aim = if against { FALSE } else { goal };
            let (page, known) = self.visible(said, &[heads, &forms_of(here)].concat());
            // Of two spellings of one fact the first is kept. What a page
            // says as `S implies false` is wanted here as a rule for F.
            let had = match self.unwind {
                Unwind::Past => [gives.as_slice(), &page].concat(),
                _ => [page.as_slice(), &gives].concat(),
            };
            let foreign = here.iter().filter(|s| !is_head(s));
            let foreign: Vec<_> = foreign.map(|s| s.form).collect();
            let others = here.iter().filter(|s| !is_head(s) && !denial(s));
            let others: Vec<_> = others.map(|s| s.form).collect();
            let case = (!foreign.is_empty()).then(|| forms.all(&foreign));
            let reached = |had: &Had| had.form == FALSE || forms.same(had.form, aim);
            let mut new = vec![];
            if !had.iter().any(reached) {
                let assumed = flat.iter().enumerate();
                let assumed = assumed.filter(|(i, s)| *i < depth || is_head(s));
                let assumed: Vec<_> = assumed.map(|(_, s)| s.clone()).collect();
                let site = Site {
                    goal: Some(aim),
                    had,
                    assumed: forms_of(&assumed),
                    suppose: Some(vec![]),
                    guard: case,
                    above: vec![],
                    unsplit: depth < flat.len(),
                };
                let known = self.known(&assumed, known);
                let span = self.asker.scope.target.conclusion_span.clone();
                let target = Target {
                    form: aim,
                    span,
                    early: false,
                };
                new = self.solve(&site, Some((&known, &target)))?;
            }
            if let Some(case) = case {
                gives = self.given_by(case, aim, &new);
                if self.unwind == Unwind::Past && !others.is_empty() {
                    let form = self
                        .asker
                        .forms
                        .implies(self.asker.forms.all(&others), goal);
                    gives[0] = Had {
                        form,
                        whole: false,
                        arm: true,
                    };
                }
            }
            rows.extend(new);
        }
        Ok(rows)
    }

    /// What is left of a finished supposition once it is gone.
    fn given_by(&self, case: F, aim: F, rows: &[Row]) -> Vec<Had> {
        let forms = &self.asker.forms;
        let had = |form, whole, arm| Had { form, whole, arm };
        let mut gives = vec![match aim == FALSE {
            true => had(forms.denied(case), false, false),
            false => had(forms.implies(case, aim), false, true),
        }];
        for line in rows.iter().filter_map(Row::line) {
            if line.form != FALSE {
                gives.push(had(forms.implies(case, line.form), false, true));
            }
            if line.kind == Kind::Rule {
                gives.push(had(line.form, true, false));
            }
        }
        gives
    }
}
