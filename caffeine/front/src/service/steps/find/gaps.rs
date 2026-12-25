//! Find the places of a half-written proof that still lack lines, and
//! prove what each is for. Nothing on the page is changed or said again.
//! New lines go to the end of an unfinished arm and the end of the proof.
use super::super::{Known, Task};
use super::ask::{Answer, Asker};
use super::form::{F, Node, T};
use super::link::Instance;
use super::page::{Cite, Kind, Line, Row};
use super::style::{Impossible, ORDER, Rules, Style};
use super::{Had, Search, Site, Stop};
use caffeine_steps::inspection::{Body, Formula, Item};
use std::cell::Cell;
use std::ops::Range;
use std::rc::Rc;

/// New lines before the byte `end` of the submitted text.
#[derive(Clone)]
pub(super) struct Gap {
    pub end: usize,
    pub rows: Vec<Row>,
    /// The rows are the `else` of the lone `if` that ends here.
    pub other: bool,
    /// The names that headings of the page give here.
    pub names: Vec<(T, String)>,
}

impl Gaps<'_, '_, '_> {
    pub(super) fn gap(&mut self, end: usize, rows: Vec<Row>) {
        self.found.push(Gap {
            end,
            rows,
            other: false,
            names: self.names.clone(),
        });
    }
}

pub(super) enum Halt {
    Solver(String),
    Open(String),
}

/// Something the page says, and the `assume` lines it stands under.
#[derive(Clone)]
pub(super) struct Said<'a> {
    pub form: F,
    pub whole: bool,
    pub arm: bool,
    /// Lifted out of its braces.
    pub free: bool,
    pub under: Vec<F>,
    pub span: Range<usize>,
    pub written: Option<Formula<'a>>,
}

#[derive(Clone)]
pub(super) struct Supposed {
    pub form: F,
    pub span: Range<usize>,
}

pub(super) fn forms_of(list: &[Supposed]) -> Vec<F> {
    list.iter().map(|s| s.form).collect()
}

#[derive(Clone)]
pub(super) struct Target {
    pub form: F,
    pub span: Range<usize>,
}

/// What becomes of the author's open `assume` lines that are no part of
/// the goal.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Unwind {
    No,
    /// Each gets its own ending, the innermost first.
    Each,
    /// The same, but a denial of the goal is left for last: with F shown
    /// under `not F` and S, the other cases go outside both.
    Past,
}

pub(super) struct Gaps<'g, 'q, 'a> {
    pub asker: &'g mut Asker<'q, 'a>,
    pub work: &'g Cell<usize>,
    /// Which of the styles is tried first.
    pub first: usize,
    pub unwind: Unwind,
    /// Give an `if` of the page its `else`.
    pub others: bool,
    pub start: Start,
    /// State every instance, then the goal, and explain nothing.
    pub bare: bool,
    pub(super) found: Vec<Gap>,
    pub(super) names: Vec<(T, String)>,
}

pub(super) type Result<T> = std::result::Result<T, Halt>;

/// What to make of the blocks that the page begins with.
#[derive(Clone, PartialEq, Eq)]
pub(super) enum Start {
    /// Finish them where they stand.
    Page,
    /// The same, with these supposed right before the first one.
    Under(Vec<F>),
    /// Leave them as they are.
    Aside,
    /// The same, and prove the statement in one piece, not part by part.
    Whole,
}

impl Start {
    pub fn aside(&self) -> bool {
        matches!(self, Start::Aside | Start::Whole)
    }
}

impl<'g, 'q, 'a> Gaps<'g, 'q, 'a> {
    pub fn new(asker: &'g mut Asker<'q, 'a>, work: &'g Cell<usize>) -> Self {
        Self {
            asker,
            work,
            first: 0,
            unwind: Unwind::No,
            others: false,
            start: Start::Page,
            bare: false,
            found: vec![],
            names: vec![],
        }
    }

    pub fn take(&mut self) -> Vec<Gap> {
        std::mem::take(&mut self.found)
    }

    fn body(&self) -> &'q Body<'a> {
        &self.asker.scope.body
    }

    pub(super) fn statement(&self) -> Target {
        let target = &self.asker.scope.target;
        Target {
            form: self.asker.forms.read(&target.statement),
            span: target.statement_span.clone(),
        }
    }

    pub(super) fn document(&mut self) -> Result<()> {
        self.found.clear();
        let body = self.body();
        if body.items.is_empty() {
            let site = Site {
                goal: Some(self.statement().form),
                ..Site::default()
            };
            let rows = self.solve(&site, None)?;
            self.gap(body.end, rows);
            return Ok(());
        }
        let said = self.arms_first(body, &[], &[], None)?;
        if self.start == Start::Whole && self.opened(body).is_empty() {
            let site = Site {
                goal: Some(self.statement().form),
                had: self.visible(&said, &[]).0,
                ..Site::default()
            };
            let rows = self.solve(&site, None)?;
            self.gap(body.end, rows);
            return Ok(());
        }
        self.outermost(body, said)
    }

    /// The goal from nothing but the rules, as for an empty proof.
    fn ask_whole(&mut self) -> Result<Answer> {
        let scope = self.asker.scope;
        let target = &scope.target;
        let opening = match &target.statement {
            Formula::Implies(head, _) => Some(head.as_ref()),
            _ => None,
        };
        let task = Task {
            source: self.asker.source,
            scope,
            facts: &[],
            opening,
            goal: match &target.statement {
                Formula::Implies(_, tail) => tail,
                whole => whole,
            },
            goal_span: target.conclusion_span.clone(),
        };
        self.asker.ask(&task, "Direct").map_err(Halt::Solver)
    }

    fn ask_here(&mut self, known: &[Known<'a>], goal: &Target) -> Result<Answer> {
        let formula = self.asker.forms.formula(goal.form);
        let task = Task {
            source: self.asker.source,
            scope: self.asker.scope,
            facts: known,
            opening: None,
            goal: &formula,
            goal_span: goal.span.clone(),
        };
        self.asker.ask(&task, "Direct").map_err(Halt::Solver)
    }

    /// Prove a site from what Z3 asks for there, then also from what it
    /// asks for when it starts from nothing.
    pub(super) fn solve(
        &mut self,
        site: &Site,
        here: Option<(&[Known<'a>], &Target)>,
    ) -> Result<Vec<Row>> {
        let first = match here {
            Some((known, goal)) => self.ask_here(known, goal)?,
            None => self.ask_whole()?,
        };
        let mut rows = first.rows;
        if let Some(found) = self.one_line(&rows, site)? {
            return Ok(found);
        }
        if first.fails {
            return Err(Halt::Open(self.fails(site)));
        }
        match self.search(&rows, site) {
            Ok(Some(found)) => return Ok(found),
            Err(Halt::Open(_)) | Ok(None) if first.unknown => {
                return Err(Halt::Open(self.unsettled(site)));
            }
            other => other?,
        };
        if here.is_some() {
            for row in self.ask_whole()?.rows {
                if !rows.iter().any(|old| old.reason == row.reason) {
                    rows.push(row);
                }
            }
            if let Some(found) = self.search(&rows, site)? {
                return Ok(found);
            }
        }
        Err(Halt::Open(self.why(&rows, site)))
    }

    fn one_line(&mut self, rows: &[Rc<Instance>], site: &Site) -> Result<Option<Vec<Row>>> {
        if site.above.is_empty() || self.bare {
            return Ok(None);
        }
        let mut site = site.clone();
        site.had.extend(site.above.iter().map(|&form| Had {
            form,
            whole: false,
            arm: false,
        }));
        let found = self.search(rows, &site)?;
        // The denials of two cases may clash, which proves nothing here.
        let says_goal = |rows: &Vec<Row>| matches!(rows.as_slice(), [Row::Line(line)] if Some(line.form) == site.goal);
        Ok(found.filter(says_goal))
    }

    fn search(&mut self, rows: &[Rc<Instance>], site: &Site) -> Result<Option<Vec<Row>>> {
        let forms = &self.asker.forms;
        if self.bare {
            return Ok(site.guard.is_none().then(|| bare(forms, rows, site)));
        }
        let step = self.asker.trace.start(
            "steps_writer",
            serde_json::json!({"goal":site.goal.map(|f| forms.show(f)),"instances":rows.len()}),
        );
        let rows = &forms.near(rows, site.goal);
        let styles = ORDER.iter().cycle().skip(self.first).take(ORDER.len());
        for &style in styles {
            let style = Style {
                impossible: match site.unsplit {
                    true => Impossible::Named,
                    false => style.impossible,
                },
                // Lines that are added to an arm of the page have no
                // place above it for their rules.
                rules_of_one_case: match site.guard {
                    Some(_) => Rules::AtStep,
                    None => style.rules_of_one_case,
                },
                ..style
            };
            let search = Search::new(forms, style, rows, site, self.work);
            match search.solve(rows, site) {
                Ok(Some(found)) => {
                    step.finish("derived", serde_json::json!({"rows":found.len()}));
                    return Ok(Some(found));
                }
                Ok(None) => {}
                Err(Stop) => {
                    step.finish("limit", serde_json::Value::Null);
                    let text = "The finder reached its work limit before it found a proof.";
                    return Err(Halt::Open(text.into()));
                }
            }
        }
        step.finish("open", serde_json::Value::Null);
        Ok(None)
    }

    /// What a goal under `suppose` may use, and the same rows for Z3.
    pub(super) fn visible(&self, said: &[Said<'a>], suppose: &[F]) -> (Vec<Had>, Vec<Known<'a>>) {
        let forms = &self.asker.forms;
        let mut had = vec![];
        let mut known = vec![];
        for row in said {
            let foreign = |f: &&F| !suppose.iter().any(|&g| forms.same(**f, g));
            let foreign: Vec<_> = row.under.iter().filter(foreign).copied().collect();
            let bound = !(foreign.is_empty() || row.whole || row.free);
            let form = match bound {
                true => forms.implies(forms.all(&foreign), row.form),
                false => row.form,
            };
            had.push(Had {
                form,
                whole: row.whole,
                arm: row.arm || bound,
            });
            let formula = match &row.written {
                Some(formula) if !bound => formula.clone(),
                _ => forms.formula(form),
            };
            known.extend(formula.parts().into_iter().map(|part| Known {
                formula: part.clone(),
                span: row.span.clone(),
                origin: "Checked fact",
                written: row.written.is_some() && !bound,
            }));
        }
        (had, known)
    }

    pub(super) fn known(&self, assumed: &[Supposed], mut facts: Vec<Known<'a>>) -> Vec<Known<'a>> {
        let mut all = vec![];
        for s in assumed {
            let formula = self.asker.forms.formula(s.form);
            all.extend(formula.parts().into_iter().map(|part| Known {
                formula: part.clone(),
                span: s.span.clone(),
                origin: "Assumption",
                written: self.asker.source[s.span.clone()].starts_with("assume"),
            }));
        }
        all.append(&mut facts);
        all
    }

    pub(super) fn leaves(&self) -> Vec<(Vec<F>, F)> {
        let site = Site::default();
        let search = Search::new(&self.asker.forms, ORDER[0], &[], &site, self.work);
        let root = super::State::default();
        let leaves = search.leaves(&root, self.statement().form).into_iter();
        let leaves = leaves.map(|leaf| match leaf {
            super::Leaf::Goal { suppose, goal } => (suppose, goal),
            super::Leaf::Chain { goal, .. } => (vec![], goal),
        });
        leaves.collect()
    }

    /// What the finder may suppose before the first block of the page. None
    /// where an `assume` of the author comes first.
    pub(super) fn starts(&self) -> Vec<Start> {
        let items = &self.body().items;
        let first = items
            .iter()
            .find(|item| matches!(item, Item::Assume { .. } | Item::Block { .. }));
        let mut starts = vec![Start::Page];
        if let Some(Item::Block { .. }) = first {
            let heads = self.leaves().into_iter().map(|(heads, _)| heads);
            starts.extend(heads.filter(|heads| !heads.is_empty()).map(Start::Under));
        }
        starts
    }

    /// The `assume` lines that the finder puts before the first block.
    pub(super) fn before(&self) -> Vec<Supposed> {
        let Start::Under(heads) = &self.start else {
            return vec![];
        };
        let span = &self.asker.scope.target.conclusion_span;
        let heads = heads.iter().map(|&form| Supposed {
            form,
            span: span.clone(),
        });
        heads.collect()
    }

    /// The open `assume` lines at one level.
    pub(super) fn opened(&self, body: &Body<'a>) -> Vec<Supposed> {
        let assumes = body.items.iter().filter_map(|item| match item {
            Item::Assume { formula, span } => Some(Supposed {
                form: self.asker.forms.read(formula),
                span: span.clone(),
            }),
            _ => None,
        });
        assumes.collect()
    }
}

/// The last resort: every instance, then the goal. It is checked like any
/// other proposal, but it does not say why.
fn bare(forms: &super::Forms, rows: &[Rc<Instance>], site: &Site) -> Vec<Row> {
    let mut goal = site.goal.expect("a goal");
    let mut heads = site.suppose.clone().unwrap_or_default();
    while let (None, Node::Implies(head, tail)) = (&site.suppose, forms.node(goal)) {
        heads.push(head);
        goal = tail;
    }
    let mut page = vec![];
    for &form in heads.iter().filter(|f| !site.assumed.contains(f)) {
        page.push(Row::Assume {
            form,
            hidden: false,
        });
    }
    let mut cites = vec![];
    // A part that may not be there is never written.
    let sure = |row: &&Rc<Instance>| row.args.iter().all(|&t| forms.sure(t));
    for row in rows.iter().filter(sure) {
        let cite = vec![Cite::Rule(row.clone())];
        page.push(Row::Line(Line::new(row.form, cite, Kind::Rule)));
        cites.push(Cite::Fact(row.form));
    }
    for head in heads.iter().chain(&site.assumed) {
        cites.extend(forms.parts(*head).iter().map(|&f| Cite::Fact(f)));
    }
    if !cites.is_empty() {
        page.push(Row::Line(Line::new(goal, cites, Kind::Goal)));
    }
    page
}
