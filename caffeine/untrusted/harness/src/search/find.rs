//! R-STEPS-FIND-01. Write a proof that says why. The search derives facts
//! by one rule at a time, splits into cases only where that is not enough,
//! and writes what the goal rests on. Nothing here is trusted. A proposal
//! counts once the checker has replayed the whole document.
//! Local derivation: of Z3's answer only the rule instances are kept, and
//! the proof is searched anew. Compare [BlanchetteEtAl2016] §4.3, which
//! instead turns the prover's own refutation around. What keeps this right
//! is the replay by the checker, never the search.
mod ask;
mod blocks;
mod cases;
mod data;
mod edit;
mod ending;
mod equal;
mod form;
mod forward;
mod gaps;
mod key;
mod leaf;
mod link;
mod missing;
mod page;
mod plan;
mod print;
mod reading;
mod reason;
mod replay;
mod state;
mod style;
mod told;
mod used;
mod values;
mod write;

pub(super) use ask::Asker;
pub(super) use replay::{Found, find};

use form::{F, Forms, Node, T};
use key::Key;
use leaf::Leaf;
use link::Instance;
use page::{Cite, Kind, Line, Row};
use plan::Plan;
use state::{How, State};
use std::cell::{Cell, RefCell};
use std::collections::BTreeSet;
use std::rc::Rc;
use style::{DEPTH, Rules, Style};
use write::{Page, Writer};

/// The search ran out of work. Nothing is known about the goal.
struct Stop;

/// Bounds all searches of one request together.
const WORK: usize = 1_000_000;

/// A formula on the page already, or given by a finished arm.
#[derive(Clone)]
struct Had {
    pub form: F,
    pub whole: bool,
    pub arm: bool,
}

/// One place that lacks lines.
#[derive(Clone, Default)]
struct Site {
    pub goal: Option<F>,
    pub had: Vec<Had>,
    /// Supposed here by guards and by open `assume` lines.
    pub assumed: Vec<F>,
    /// To be supposed first, by new lines, unless listed in `assumed`.
    pub suppose: Option<Vec<F>>,
    /// The case this place is inside, if it is an arm.
    pub guard: Option<F>,
    /// Denials of the cases above that already give the goal. The checker
    /// grants them to a line that says the goal, and to no other.
    pub above: Vec<F>,
    /// No block may be written here.
    pub unsplit: bool,
}

/// A part of the goal with what proves it.
enum Part {
    Plan { suppose: Vec<F>, plan: Plan },
    Chain { goal: F, links: Vec<F> },
}

struct Search<'s, 'a> {
    forms: &'s Forms<'a>,
    style: Style,
    /// Every formula written in a rule, the goal or the page. Goals of the
    /// search and splits are taken from here.
    wanted: Vec<F>,
    /// The terms written there. Empty where nothing speaks of equality.
    terms: BTreeSet<T>,
    /// The same terms for the checker's own closure under equations.
    book: equal::Book<'a>,
    rows: Vec<Rc<Instance>>,
    /// The values that have forms. Empty in a file without data types.
    values: Vec<T>,
    /// What the place is for. A rule that says just this is stated so.
    goal: Option<F>,
    banned: Cell<Key>,
    /// Refute no case, only split.
    direct: Cell<bool>,
    /// Places where no split helps: what is supposed there, how many facts
    /// there are and how deep the look went.
    hopeless: RefCell<BTreeSet<(Vec<Key>, usize, usize)>>,
    work: &'s Cell<usize>,
}

impl<'s, 'a> Search<'s, 'a> {
    fn new(
        forms: &'s Forms<'a>,
        style: Style,
        rows: &[Rc<Instance>],
        site: &Site,
        work: &'s Cell<usize>,
    ) -> Self {
        let rules: BTreeSet<_> = rows.iter().map(|row| forms.tidy(row.form)).collect();
        let mut search = Self {
            forms,
            style,
            wanted: vec![],
            terms: BTreeSet::new(),
            book: equal::Book::default(),
            rows: rows.to_vec(),
            values: vec![],
            goal: site.goal,
            banned: Cell::new(0),
            direct: Cell::new(false),
            hopeless: RefCell::default(),
            work,
        };
        let had = site.had.iter().map(|had| had.form);
        let supposed = site.assumed.iter().chain(site.suppose.iter().flatten());
        let sources = rows.iter().map(|row| forms.tidy(row.form));
        let sources = sources.chain(site.goal);
        let mut seen = BTreeSet::new();
        for source in sources.chain(had).chain(supposed.copied()) {
            for f in forms.within(source) {
                if seen.insert(f) && forms.fixed(f).is_none() && !rules.contains(&f) {
                    search.wanted.push(f);
                }
            }
        }
        let said = rows.iter().map(|row| row.form).chain(site.goal);
        let said: Vec<_> = said.flat_map(|f| forms.atoms(f)).collect();
        search.values_of(&[said.as_slice(), &search.wanted].concat());
        if !search.values.is_empty() || said.iter().any(|&atom| forms.sides(atom).is_some()) {
            for atom in said.into_iter().chain(search.wanted.iter().copied()) {
                for t in forms.operands(atom) {
                    forms.subterms(t, &mut search.terms);
                }
            }
            search.book = equal::Book::new(forms, &search.terms);
        }
        search
    }

    fn spend(&self, units: usize) -> Result<(), Stop> {
        let left = self.work.get().checked_sub(units);
        self.work.set(left.unwrap_or(0));
        left.map(|_| ()).ok_or(Stop)
    }

    fn root(&self, rows: &[Rc<Instance>], site: &Site) -> State {
        let mut root = State {
            guard: site.guard,
            ..State::default()
        };
        for &f in &site.assumed {
            self.suppose(&mut root, f);
        }
        for had in &site.had {
            let (whole, arm) = (had.whole, had.arm);
            self.place(
                &mut root,
                self.forms.tidy(had.form),
                How::Had { whole, arm },
                vec![],
            );
        }
        for row in rows {
            // The others wait until the form of a value is known.
            if row.args.iter().all(|&t| self.forms.sure(t)) {
                let form = self.forms.tidy(row.form);
                self.place(&mut root, form, How::Given(row.clone()), vec![]);
            }
        }
        root
    }

    fn write_chain(&self, root: &State, goal: F, links: &[F], rows: &mut Vec<Row>) {
        let mut cites = vec![Cite::Fact(self.forms.all(links))];
        for &link in links {
            cites.push(Cite::Fact(link));
            let fact = &root.facts[self.forms.key(link)];
            if let How::Given(rule) = &fact.how {
                let cite = vec![Cite::Rule(rule.clone())];
                rows.push(Row::Line(Line::new(link, cite, Kind::Rule)));
            }
        }
        let mut line = Line::new(goal, cites, Kind::Goal);
        line.from = links.to_vec();
        rows.push(Row::Line(line));
    }

    fn solve(&self, rows: &[Rc<Instance>], site: &Site) -> Result<Option<Vec<Row>>, Stop> {
        let goal = site.goal.expect("a goal");
        let root = self.root(rows, site);
        if let Some(fact) = root.facts.get(self.forms.key(goal))
            && let How::Given(rule) = &fact.how
        {
            // The rule says just what is to be shown.
            let line = Line::new(goal, vec![Cite::Rule(rule.clone())], Kind::Rule);
            return Ok(Some(vec![Row::Line(line)]));
        }
        let leaves = match &site.suppose {
            Some(suppose) => vec![Leaf::Goal {
                suppose: suppose.clone(),
                goal,
            }],
            None => self.leaves(&root, goal),
        };
        let depth = if site.unsplit { 0 } else { DEPTH };
        let mut parts = vec![];
        for leaf in leaves {
            parts.push(match leaf {
                Leaf::Chain { goal, links } => Part::Chain { goal, links },
                Leaf::Goal { suppose, goal } => {
                    let Some(plan) = self.leaf(&root, &suppose, goal, depth)? else {
                        return Ok(None);
                    };
                    Part::Plan { suppose, plan }
                }
            });
        }
        let rows = self.write(&root, &parts, site, false);
        let rows = rows.or_else(|| self.write(&root, &parts, site, true));
        let rows = rows.unwrap_or_default();
        Ok(Some(match site.guard {
            Some(_) => rows,
            None => arranged(self.forms, rows, &self.style),
        }))
    }

    /// The parts of the goal one after another. With `apart`, each but the
    /// last is a block of its own. Without it, none if there are cases below
    /// an `assume` of another part, since they would stand under it too.
    fn write(&self, root: &State, parts: &[Part], site: &Site, apart: bool) -> Option<Vec<Row>> {
        let mut rows = vec![];
        let mut done = BTreeSet::new();
        for (i, part) in parts.iter().enumerate() {
            let (suppose, plan) = match part {
                Part::Plan { suppose, plan } => (suppose, plan),
                Part::Chain { goal, links } => {
                    self.write_chain(root, *goal, links, &mut rows);
                    continue;
                }
            };
            let apart = apart && i + 1 < parts.len() && !suppose.is_empty();
            let mut page = Page::default();
            let mut writer = Writer::new(self, plan, done.clone());
            writer.plan(plan, &mut page, site.guard.is_none() && !apart);
            let opened = |row: &Row| matches!(row, Row::Assume { .. });
            let cases = |row: &Row| matches!(row, Row::Block(_));
            if rows.iter().any(opened) && page.rows.iter().any(cases) {
                return None;
            }
            let rule = |row: &Row| row.line().is_some_and(Line::is_rule);
            let stated = page.rows.iter().filter(|row| rule(row));
            let stated: Vec<_> = stated.filter_map(Row::line).collect();
            done.extend(stated.iter().map(|line| self.forms.key(line.form)));
            // A rule that is the goal itself needs no `assume` before it.
            if page.silent && stated.len() == page.rows.len() {
                rows.append(&mut page.rows);
            } else if apart {
                let (rules, own): (Vec<_>, Vec<_>) = page.rows.into_iter().partition(rule);
                rows.extend(rules);
                if !own.is_empty() {
                    rows.push(blocks::one_case(self.forms, self.forms.all(suppose), own));
                }
            } else {
                let new = suppose.iter().filter(|f| !site.assumed.contains(f));
                rows.extend(new.map(|&form| Row::Assume {
                    form,
                    hidden: false,
                }));
                rows.append(&mut page.rows);
            }
        }
        Some(rows)
    }

    /// The first condition that keeps a rule from being used, for the
    /// message when no proof is found.
    fn blocked(&self, rows: &[Rc<Instance>], site: &Site) -> Option<String> {
        let mut root = self.root(rows, site);
        for &f in site.suppose.iter().flatten() {
            self.suppose(&mut root, f);
        }
        self.saturate(&mut root).ok()?;
        rows.iter().find_map(|row| {
            let (heads, result) = self.forms.conditions(row.form);
            let open = heads.iter().find(|&&f| self.unknown(&root, f))?;
            let wanted = matches!(self.forms.node(row.form), Node::Implies(..))
                && self.unknown(&root, result);
            let (rule, open) = (&row.reason, self.forms.show(*open));
            wanted.then(|| format!("One blocked step is {rule}, which needs {open}."))
        })
    }
}

/// Put the rules where the style wants them.
fn arranged(forms: &Forms, mut rows: Vec<Row>, style: &Style) -> Vec<Row> {
    let first = |rules| rules == Rules::First;
    if !first(style.rules) {
        return rows;
    }
    rows.retain(|row| !matches!(row, Row::Blank));
    let mut found = vec![];
    page::rules_of(&mut rows, first(style.rules_of_one_case), &mut found);
    let mut seen = BTreeSet::new();
    found.retain(|row| row.line().is_some_and(|line| seen.insert(line.form)));
    // In the order in which the argument takes them up.
    // One that gives a fact without a line of its own is met by that fact.
    let used = page::uses(forms, &rows);
    found.sort_by_cached_key(|row| {
        let says = row.line().map(|line| line.form);
        let says = says.map(|f| [forms.key(f), forms.key(forms.conditions(f).1)]);
        let met = |line: &Vec<Key>| says.is_some_and(|says| says.iter().any(|f| line.contains(f)));
        used.iter().position(met).unwrap_or(used.len())
    });
    if !found.is_empty() && !rows.is_empty() {
        found.push(Row::Blank);
    }
    found.extend(rows);
    found
}
