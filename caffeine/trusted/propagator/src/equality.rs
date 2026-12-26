//! R-STEPS-11. [NieuwenhuisOliveras2005] Equality inside the forcing. When
//! forcing has settled, join the terms of the equations that hold and write
//! what follows as clauses, such as `a = b` and P(a) give P(b). Each clause
//! is true by form, so levels, marks, undoing and evidence need nothing new.
//! With no equation written there is no work.
mod apart;
mod values;

use super::Exhausted;
use super::letters::{Letters, Lit, Owner};
use super::state::{Level, NEVER, Slot, State, spend};
use caffeine_closure::{Classes, Node, Terms};
use caffeine_language::forms::Forms;
use caffeine_language::syntax::Atom;
use caffeine_language::types::Symbol;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

/// The atoms as rows of terms. An equation is an atom named `=`.
#[derive(Default)]
pub(super) struct Equality<'a> {
    // Atoms written before the first equation wait here. They stay, since a
    // question that writes the first one is forgotten again.
    waiting: Vec<(Lit, Atom<'a>)>,
    terms: Terms<'a>,
    atoms: Vec<(Lit, Symbol<'a>, Vec<Node>)>,
    active: bool,
    known: BTreeSet<Vec<Lit>>,
    classes: Classes<'a, Lit>,
    forms: Rc<Forms<'a>>,
}

/// Where the atoms stood before a question.
pub(super) struct Mark {
    // None once an equation was written.
    waiting: Option<usize>,
    atoms: usize,
    terms: usize,
}

const EQUALS: &str = "=";

impl<'a> Equality<'a> {
    /// The part of a written form needs no equation to be known.
    pub fn new(forms: Rc<Forms<'a>>) -> Self {
        Self {
            active: !forms.is_empty(),
            forms,
            ..Self::default()
        }
    }

    pub fn add(&mut self, lit: Lit, atom: &Atom<'a>) {
        if self.active {
            return self.file(lit, atom);
        }
        if !matches!(atom, Atom::Equal(..)) {
            return self.waiting.push((lit, atom.clone()));
        }
        self.active = true;
        let waiting = std::mem::take(&mut self.waiting);
        waiting.iter().for_each(|(lit, atom)| self.file(*lit, atom));
        self.waiting = waiting;
        self.file(lit, atom);
    }

    fn file(&mut self, lit: Lit, atom: &Atom<'a>) {
        let (name, args) = match atom {
            Atom::Equal(left, right) | Atom::Is(left, right) => {
                (Symbol::sign(EQUALS), vec![left, right])
            }
            Atom::Predicate(term) => (term.name.clone(), term.args.iter().flatten().collect()),
        };
        let args = args.into_iter().map(|t| self.terms.add(t)).collect();
        self.atoms.push((lit, name, args));
    }

    pub fn mark(&self) -> Mark {
        Mark {
            waiting: (!self.active).then_some(self.waiting.len()),
            atoms: self.atoms.len(),
            terms: self.terms.nodes.len(),
        }
    }

    /// Also drop every clause that equality wrote.
    pub fn rewind(&mut self, mark: Mark) {
        self.known.clear();
        self.classes = Classes::default();
        self.atoms.truncate(mark.atoms);
        self.terms.truncate(mark.terms);
        if let Some(waiting) = mark.waiting {
            self.active = false;
            self.waiting.truncate(waiting);
        }
    }

    /// A value to compare, though no atom has it. Only for files with data
    /// types, where equality always joins in.
    pub fn term(&mut self, term: &caffeine_language::syntax::Term<'a>) -> Node {
        self.terms.add(term)
    }

    /// Every written term, its arguments first.
    pub fn nodes(&self) -> &[(Symbol<'a>, Vec<Node>)] {
        &self.terms.nodes
    }

    /// The class of a term once the rows are forced.
    pub fn class(&self, node: Node) -> usize {
        self.classes.class(node)
    }

    pub fn active(&self) -> bool {
        self.active
    }

    pub fn size(&self) -> usize {
        self.atoms.len()
    }
}

impl Letters<'_> {
    /// Add clauses that are new. Says whether there were any.
    fn conclude(&mut self, found: Vec<Vec<Lit>>) -> bool {
        let before = self.clauses.len();
        for mut lits in found {
            lits.sort_unstable();
            lits.dedup();
            if self.equality.known.insert(lits.clone()) {
                self.clause(lits, Owner::Equality);
            }
        }
        self.clauses.len() > before
    }
}

type Row<'e, 'a> = &'e (Lit, Symbol<'a>, Vec<Node>);

struct Closure<'e, 'a> {
    state: &'e State,
    db: &'e Letters<'a>,
    classes: Classes<'a, Lit>,
    found: Vec<Vec<Lit>>,
}

impl State {
    /// Write what the equations in force add to the settled letters. False
    /// if there is nothing new.
    pub(super) fn equate(&self, db: &mut Letters, work: &mut usize) -> Result<bool, Exhausted> {
        let kept = std::mem::take(&mut db.equality.classes);
        let (found, classes) = self.conclusions(db, kept, work)?;
        db.equality.classes = classes;
        Ok(db.conclude(found))
    }

    fn conclusions<'a>(
        &self,
        db: &Letters<'a>,
        kept: Classes<'a, Lit>,
        work: &mut usize,
    ) -> Result<(Vec<Vec<Lit>>, Classes<'a, Lit>), Exhausted> {
        let equality = &db.equality;
        spend(work, equality.atoms.len())?;
        let equations = equality.atoms.iter().filter(|row| row.1.text() == EQUALS);
        let mut holding: Vec<_> = equations
            .filter(|row| self.level(row.0) < NEVER)
            .map(|row| (self.level(row.0), row.0, row.2[0], row.2[1]))
            .collect();
        holding.sort_unstable();
        let mut closure = Closure {
            state: self,
            db,
            classes: if kept.fits(&equality.terms, &holding) {
                kept
            } else {
                Classes::new(&equality.terms, &holding, &equality.forms, *work)
            },
            found: vec![],
        };
        // All of this is paid below. Go no further than that can be paid.
        closure.classes.limit = *work;
        let mut groups = BTreeMap::<_, Vec<Row>>::new();
        for row in &equality.atoms {
            groups.entry(closure.key(row)).or_default().push(row);
        }
        let marks = self.marking && {
            let cited = |lit| [Slot::Given, Slot::Built].map(|s| self.mark_of(lit, s).level);
            closure
                .classes
                .mark(|lit| cited(lit).iter().any(|&l| l < NEVER))
        };
        for ((name, classes), rows) in &groups {
            if closure.classes.spent() {
                *work = 0;
                return Err(Exhausted);
            }
            if name.text() == EQUALS && classes[0] == classes[1] {
                closure.join(rows, marks);
            } else if rows.len() > 1 {
                closure.carry(rows, marks);
            }
        }
        closure.clash(marks);
        closure.circle(marks);
        closure.separate();
        spend(work, closure.classes.work)?;
        spend(work, closure.found.iter().map(Vec::len).sum())?;
        let Closure {
            mut classes, found, ..
        } = closure;
        classes.work = 0;
        Ok((found, classes))
    }
}

impl<'a> Closure<'_, 'a> {
    // An equation reads the same both ways.
    fn key(&self, row: Row<'_, 'a>) -> (Symbol<'a>, Vec<usize>) {
        let mut classes: Vec<_> = row.2.iter().map(|&n| self.classes.class(n)).collect();
        if row.1.text() == EQUALS {
            classes.sort_unstable();
        }
        (row.1.clone(), classes)
    }

    fn cited(&self, lit: Lit) -> bool {
        let level = |slot| self.state.mark_of(lit, slot).level;
        level(Slot::Given) < NEVER || level(Slot::Built) < NEVER
    }

    fn pairs(&self, from: Row, to: Row) -> Vec<(Node, Node)> {
        let same = |a: Node, b: Node| self.classes.class(a) == self.classes.class(b);
        let (a, b) = (&from.2, &to.2);
        if from.1.text() == EQUALS && !(same(a[0], b[0]) && same(a[1], b[1])) {
            return vec![(a[0], b[1]), (a[1], b[0])];
        }
        a.iter().copied().zip(b.iter().copied()).collect()
    }

    fn conclude(&mut self, premises: BTreeSet<Lit>, result: Lit) {
        let lits = premises.into_iter().map(|l| !l);
        self.found.push(lits.chain([result]).collect());
    }

    // The mark matters where the letter is denied, or where a written
    // clause goes on from it.
    // Compare [NieuwenhuisOliverasTinelli2006] §5.1: few reasons are ever
    // used, so give them on demand. Adapted: they are still written at once,
    // but the second try leaves out the marks of parts.
    fn open_to_mark(&self, lit: Lit) -> bool {
        if self.cited(lit) {
            return false;
        }
        let goes_on = |data: bool| {
            let mut clauses = self.db.falsifies[lit.index()].iter();
            clauses.any(|&id| match self.db.clauses[id].owner {
                Owner::Equality => false,
                Owner::Data => data,
                _ => true,
            })
        };
        if self.state.level(!lit) < NEVER || goes_on(false) {
            return true;
        }
        let hidden = goes_on(true);
        if self.db.brief && hidden {
            self.db.hid.set(true);
            return false;
        }
        hidden
    }

    // Equations between two terms already joined.
    fn join(&mut self, rows: &[Row], marks: bool) {
        for row in rows {
            if self.classes.spent() {
                return;
            }
            let (left, right) = (row.2[0], row.2[1]);
            let level = self.state.level(row.0);
            if level > self.classes.joined(left, right) {
                let mut premises = BTreeSet::new();
                self.classes.explain(left, right, &mut premises);
                self.conclude(premises, row.0);
            }
            let mut premises = BTreeSet::new();
            if marks
                && self.open_to_mark(row.0)
                && self.classes.explain_marked(left, right, &mut premises)
                && !premises.contains(&row.0)
            {
                self.conclude(premises, row.0);
            }
        }
    }

    // One atom settles every atom with equal arguments, true or false.
    fn carry(&mut self, rows: &[Row], marks: bool) {
        for negative in [false, true] {
            let sign = |row: Row| if negative { !row.0 } else { row.0 };
            let mut known: Vec<Row> = rows
                .iter()
                .copied()
                .filter(|row| self.state.level(sign(row)) < NEVER)
                .collect();
            known.sort_by_key(|row| self.state.level(sign(row)));
            let Some(&first) = known.first() else {
                continue;
            };
            let least = self.state.level(sign(first));
            for &row in rows
                .iter()
                .filter(|row| self.state.level(sign(row)) > least)
            {
                if self.classes.spent() {
                    return;
                }
                let pairs = self.pairs(first, row);
                let joined = pairs.iter().map(|&(a, b)| self.classes.joined(a, b));
                if self.state.level(sign(row)) <= joined.fold(least, Level::max) {
                    continue;
                }
                let mut premises = BTreeSet::from([sign(first)]);
                for (a, b) in pairs {
                    self.classes.explain(a, b, &mut premises);
                }
                self.conclude(premises, sign(row));
            }
            if marks {
                for row in rows {
                    if self.open_to_mark(sign(row)) {
                        self.carry_mark(&known, row, sign);
                    }
                }
            }
        }
    }

    fn carry_mark(&mut self, known: &[Row], row: Row, sign: impl Fn(Row) -> Lit) {
        for &from in known.iter().filter(|from| from.0 != row.0) {
            if self.classes.spent() {
                return;
            }
            let pairs = self.pairs(from, row);
            for at in 0..pairs.len() {
                let mut premises = BTreeSet::from([sign(from)]);
                let (a, b) = pairs[at];
                if !self.classes.explain_marked(a, b, &mut premises) {
                    continue;
                }
                for (_, &(a, b)) in pairs.iter().enumerate().filter(|(i, _)| *i != at) {
                    self.classes.explain(a, b, &mut premises);
                }
                self.conclude(premises, sign(row));
                return;
            }
        }
    }
}
