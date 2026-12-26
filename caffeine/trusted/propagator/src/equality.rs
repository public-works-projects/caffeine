//! R-STEPS-11. [NieuwenhuisOliveras2005] Equality inside the forcing. When
//! forcing has settled, join the terms of the equations that hold and write
//! what follows as clauses, such as `a = b` and P(a) give P(b). Each clause
//! is true by form, so levels, marks, undoing and evidence need nothing new.
//! With no equation written there is no work.
use super::Exhausted;
use super::letters::{Letters, Lit, Owner};
use super::state::{Level, NEVER, Slot, State, spend};
use caffeine_closure::{Classes, Node, Terms};
use caffeine_language::forms::Forms;
use caffeine_language::syntax::Atom;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

/// The atoms as rows of terms. An equation is an atom named `=`.
#[derive(Default)]
pub(super) struct Equality<'a> {
    // Atoms written before the first equation wait here.
    waiting: Vec<(Lit, Atom<'a>)>,
    terms: Terms<'a>,
    atoms: Vec<(Lit, &'a str, Vec<Node>)>,
    active: bool,
    known: BTreeSet<Vec<Lit>>,
    classes: Classes<'a, Lit>,
    forms: Rc<Forms<'a>>,
}

/// Where the atoms stood before a question.
pub(super) struct Mark<'a> {
    // None once an equation was written.
    waiting: Option<Vec<(Lit, Atom<'a>)>>,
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
        self.active |= matches!(atom, Atom::Equal(..));
        self.waiting.push((lit, atom.clone()));
        if self.active {
            for (lit, atom) in std::mem::take(&mut self.waiting) {
                let (name, args) = match &atom {
                    Atom::Equal(left, right) | Atom::Is(left, right) => (EQUALS, vec![left, right]),
                    Atom::Predicate(term) => (term.name, term.args.iter().flatten().collect()),
                };
                let args = args.into_iter().map(|t| self.terms.add(t)).collect();
                self.atoms.push((lit, name, args));
            }
        }
    }

    pub fn mark(&self) -> Mark<'a> {
        Mark {
            waiting: (!self.active).then(|| self.waiting.clone()),
            atoms: self.atoms.len(),
            terms: self.terms.nodes.len(),
        }
    }

    /// Also drop every clause that equality wrote.
    pub fn rewind(&mut self, mark: Mark<'a>) {
        self.known.clear();
        self.classes = Classes::default();
        self.atoms.truncate(mark.atoms);
        self.terms.truncate(mark.terms);
        if let Some(waiting) = mark.waiting {
            self.active = false;
            self.waiting = waiting;
        }
    }

    /// A value to compare, though no atom has it. Only for files with data
    /// types, where equality always joins in.
    pub fn term(&mut self, term: &caffeine_language::syntax::Term<'a>) -> Node {
        self.terms.add(term)
    }

    /// Every written term, its arguments first.
    pub fn nodes(&self) -> &[(&'a str, Vec<Node>)] {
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

type Row<'e, 'a> = &'e (Lit, &'a str, Vec<Node>);

// Why an equation between two classes is refuted. All pairs but the gap are
// equal, and `no` denies what `yes` says.
#[derive(Clone)]
struct Refuted<'e, 'a> {
    level: Level,
    yes: Option<Row<'e, 'a>>,
    no: Row<'e, 'a>,
    gap: (Node, Node),
    equal: Vec<(Node, Node)>,
}

// For each equation the outermost reason, then the outermost cited one.
type Best<'e, 'a> = BTreeMap<Lit, (Row<'e, 'a>, [Option<Refuted<'e, 'a>>; 2])>;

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
        let equations = equality.atoms.iter().filter(|row| row.1 == EQUALS);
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
                Classes::new(&equality.terms, &holding, &equality.forms)
            },
            found: vec![],
        };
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
            // It is paid below. Go no further than that can be paid.
            if closure.classes.work > *work {
                return Err(Exhausted);
            }
            if *name == EQUALS && classes[0] == classes[1] {
                closure.join(rows, marks);
            } else if rows.len() > 1 {
                closure.carry(rows, marks);
            }
        }
        closure.clash(marks);
        closure.circle(marks);
        closure.separate();
        spend(work, equality.atoms.len() + closure.classes.work)?;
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
    fn key(&self, row: Row<'_, 'a>) -> (&'a str, Vec<usize>) {
        let mut classes: Vec<_> = row.2.iter().map(|&n| self.classes.class(n)).collect();
        if row.1 == EQUALS {
            classes.sort_unstable();
        }
        (row.1, classes)
    }

    fn cited(&self, lit: Lit) -> bool {
        let level = |slot| self.state.mark_of(lit, slot).level;
        level(Slot::Given) < NEVER || level(Slot::Built) < NEVER
    }

    fn pairs(&self, from: Row, to: Row) -> Vec<(Node, Node)> {
        let same = |a: Node, b: Node| self.classes.class(a) == self.classes.class(b);
        let (a, b) = (&from.2, &to.2);
        if from.1 == EQUALS && !(same(a[0], b[0]) && same(a[1], b[1])) {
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
    fn open_to_mark(&self, lit: Lit) -> bool {
        let written = |&id: &usize| match self.db.clauses[id].owner {
            Owner::Equality => false,
            Owner::Data => !self.db.brief,
            _ => true,
        };
        !self.cited(lit)
            && (self.state.level(!lit) < NEVER
                || self.db.falsifies[lit.index()].iter().any(written))
    }

    // Equations between two terms already joined.
    fn join(&mut self, rows: &[Row], marks: bool) {
        for row in rows {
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

// Local derivation: congruence read backwards. P(a) and not P(b) refute
// a = b when all other arguments are equal. Only written equations are
// asked for, so this makes no new terms.
impl<'e, 'a> Closure<'e, 'a> {
    fn separate(&mut self) {
        let db = self.db;
        let mut wanted = BTreeMap::<_, Vec<Row>>::new();
        for row in db.equality.atoms.iter().filter(|row| row.1 == EQUALS) {
            if self.state.level(row.0) == NEVER && self.state.level(!row.0) == NEVER {
                wanted.entry(self.key(row).1).or_default().push(row);
            }
        }
        if wanted.is_empty() {
            return;
        }
        let mut holding = BTreeMap::<_, Vec<Row>>::new();
        for row in &db.equality.atoms {
            if self.state.level(row.0) < NEVER {
                holding.entry(row.1).or_default().push(row);
            }
        }
        let mut best = Best::new();
        self.differing(&wanted);
        for no in &db.equality.atoms {
            if self.state.level(!no.0) == NEVER {
                continue;
            }
            if no.1 == EQUALS {
                self.apart(None, no, vec![(no.2[0], no.2[1])], &wanted, &mut best);
                continue;
            }
            for yes in holding.get(no.1).into_iter().flatten() {
                self.classes.work += 1;
                let pairs = yes.2.iter().zip(&no.2);
                let class = |&node| self.classes.class(node);
                if pairs.filter(|(a, b)| class(a) != class(b)).count() == 1 {
                    let pairs = self.pairs(yes, no);
                    self.apart(Some(yes), no, pairs, &wanted, &mut best);
                }
            }
        }
        for (row, reasons) in best.into_values() {
            for reason in reasons.into_iter().flatten() {
                self.refute(row, &reason);
            }
        }
    }

    // Exactly one argument differs. Look inside it for the same reason.
    // A refuted equation stands alone: not f(a) = f(b) refutes a = b.
    fn apart(
        &mut self,
        yes: Option<Row<'e, 'a>>,
        no: Row<'e, 'a>,
        mut pairs: Vec<(Node, Node)>,
        wanted: &BTreeMap<Vec<usize>, Vec<Row<'e, 'a>>>,
        best: &mut Best<'e, 'a>,
    ) {
        let db = self.db;
        let terms = &db.equality.terms.nodes;
        let mut equal = vec![];
        loop {
            self.classes.work += pairs.len();
            let same = |p: &(Node, Node)| self.classes.class(p.0) == self.classes.class(p.1);
            let (joined, gaps): (Vec<_>, Vec<_>) = pairs.into_iter().partition(same);
            equal.extend(joined);
            let [gap] = gaps[..] else { return };
            let reason = Refuted {
                level: 0,
                yes,
                no,
                gap,
                equal: equal.clone(),
            };
            self.offer(reason, wanted, best);
            let (left, right) = (&terms[gap.0], &terms[gap.1]);
            if left.0 != right.0 || left.1.len() != right.1.len() {
                return;
            }
            let args = left.1.iter().zip(&right.1);
            pairs = args.map(|(&a, &b)| (a, b)).collect();
        }
    }

    // How far out a reason holds is known without its equations, so only
    // the reasons that are kept are explained.
    fn offer(
        &self,
        mut reason: Refuted<'e, 'a>,
        wanted: &BTreeMap<Vec<usize>, Vec<Row<'e, 'a>>>,
        best: &mut Best<'e, 'a>,
    ) {
        let (left, right) = reason.gap;
        let mut key = vec![self.classes.class(left), self.classes.class(right)];
        key.sort_unstable();
        let lits = [Some(!reason.no.0), reason.yes.map(|yes| yes.0)];
        let cited = self.state.marking && lits.iter().flatten().any(|&lit| self.cited(lit));
        let lits = lits.into_iter().flatten().map(|lit| self.state.level(lit));
        let joined = |&(a, b): &(Node, Node)| self.classes.joined(a, b);
        let level = lits.chain(reason.equal.iter().map(joined)).max();
        for &row in wanted.get(&key).into_iter().flatten() {
            let ends = self.ends(reason.gap, row);
            reason.level = level.max(ends.iter().map(joined).max()).unwrap_or(0);
            let kept = &mut best.entry(row.0).or_insert((row, [None, None])).1;
            for (kept, fits) in kept.iter_mut().zip([true, cited]) {
                if fits && kept.as_ref().is_none_or(|old| reason.level < old.level) {
                    *kept = Some(reason.clone());
                }
            }
        }
    }

    // What joins the two sides of the gap to those of the equation.
    fn ends(&self, gap: (Node, Node), row: Row) -> Vec<(Node, Node)> {
        self.pairs(&(row.0, EQUALS, vec![gap.0, gap.1]), row)
    }

    fn refute(&mut self, row: Row, reason: &Refuted) {
        let mut premises = BTreeSet::from([!reason.no.0]);
        premises.extend(reason.yes.map(|yes| yes.0));
        let ends = self.ends(reason.gap, row);
        for &(a, b) in reason.equal.iter().chain(&ends) {
            self.classes.explain(a, b, &mut premises);
        }
        self.conclude(premises, !row.0);
    }
}

// What forms say of equations. Every conclusion is again a clause that is
// true by form, with the equations that led to it.
impl Closure<'_, '_> {
    // One contradiction says as much as many, so only the outermost is
    // explained, and only if none is known that far out.
    fn improves(&self, level: Level) -> bool {
        self.state.clash.is_none_or(|clash| level < clash.level)
    }

    // These pairs cannot all be equal.
    fn refuse(&mut self, pairs: &[(Node, Node)]) {
        let mut premises = BTreeSet::new();
        for &(a, b) in pairs {
            self.classes.explain(a, b, &mut premises);
        }
        self.found.push(premises.into_iter().map(|l| !l).collect());
    }

    // Equal values of two forms.
    fn clash(&mut self, marks: bool) {
        let level = |pair: &(Node, Node)| self.classes.joined(pair.0, pair.1);
        let first = self.classes.clashes.iter().min_by_key(|pair| level(pair));
        let first = first.copied();
        let first = first.filter(|pair| self.improves(level(pair)));
        self.classes.work += self.classes.clashes.len();
        if let Some(pair) = first {
            self.refuse(&[pair]);
        }
        // A citation can join two other terms of the same two forms.
        let pairs = if marks {
            self.classes.clashing()
        } else {
            vec![]
        };
        for (one, other) in pairs {
            let mut premises = BTreeSet::new();
            if self.classes.explain_marked(one, other, &mut premises) {
                self.found.push(premises.into_iter().map(|l| !l).collect());
            }
        }
    }

    // A value that would be a part of itself.
    fn circle(&mut self, marks: bool) {
        let level = |circle: &Vec<(Node, Node)>| {
            let steps = circle.iter().map(|&(a, b)| self.classes.joined(a, b));
            steps.max().unwrap_or(0)
        };
        let first = self
            .classes
            .circles
            .iter()
            .min_by_key(|circle| level(circle));
        let first = first.filter(|circle| self.improves(level(circle)));
        let first = first.cloned();
        self.classes.work += self.classes.circles.iter().map(Vec::len).sum::<usize>();
        if let Some(circle) = first {
            self.refuse(&circle);
        }
        let mut open = marks;
        let circles = if marks {
            self.classes.circles.clone()
        } else {
            BTreeSet::new()
        };
        for circle in circles {
            for at in 0..circle.len() {
                let mut premises = BTreeSet::new();
                let (a, b) = circle[at];
                if !self.classes.explain_marked(a, b, &mut premises) {
                    continue;
                }
                for (_, &(a, b)) in circle.iter().enumerate().filter(|(i, _)| *i != at) {
                    self.classes.explain(a, b, &mut premises);
                }
                self.found.push(premises.into_iter().map(|l| !l).collect());
                open = false;
                break;
            }
        }
        // The citation may close another circle than the shortest.
        if !open || self.classes.circles.is_empty() {
            return;
        }
        for circle in self.classes.round() {
            let mut premises = BTreeSet::new();
            let (a, b) = circle[0];
            if self.classes.explain_marked(a, b, &mut premises) {
                for &(a, b) in &circle[1..] {
                    self.classes.explain(a, b, &mut premises);
                }
                self.found.push(premises.into_iter().map(|l| !l).collect());
                return;
            }
        }
    }

    // Written equations between values whose forms, or whose parts, differ.
    // [BarrettEtAl2007] §3.3, Decompose and Refine with Empty, read
    // backwards: values with two forms, or with one unequal part, are
    // unequal. There the equation is supposed and refuted. Here its denial
    // is concluded, only for written equations, and `seen` keeps the walk
    // finite. Rule Cycle the same way: a value is not one of its parts.
    fn differing(&mut self, wanted: &BTreeMap<Vec<usize>, Vec<Row>>) {
        if self.db.forms.is_empty() {
            return;
        }
        let mut denied = BTreeMap::new();
        for row in self.db.equality.atoms.iter().filter(|row| row.1 == EQUALS) {
            if self.state.level(!row.0) < NEVER {
                let old = denied.entry(self.key(row).1).or_insert(row);
                if self.state.level(!row.0) < self.state.level(!old.0) {
                    *old = row;
                }
            }
        }
        for row in wanted.values().flatten() {
            let (left, right) = (row.2[0], row.2[1]);
            let mut premises = BTreeSet::new();
            let mut seen = BTreeSet::new();
            if self.differ((left, right), &denied, &mut seen, &mut premises) {
                self.conclude(premises, !row.0);
            }
        }
    }

    // Look inside each pair of values once, so a value may contain itself.
    fn differ(
        &mut self,
        (left, right): (Node, Node),
        denied: &BTreeMap<Vec<usize>, Row>,
        seen: &mut BTreeSet<Vec<usize>>,
        premises: &mut BTreeSet<Lit>,
    ) -> bool {
        let mut key = vec![self.classes.class(left), self.classes.class(right)];
        key.sort_unstable();
        self.classes.work += 1;
        if key[0] == key[1] || !seen.insert(key.clone()) {
            return false;
        }
        if let Some(no) = denied.get(&key) {
            premises.insert(!no.0);
            let ends = (EQUALS, vec![left, right]);
            for (a, b) in self.pairs(&(no.0, ends.0, ends.1), no) {
                self.classes.explain(a, b, premises);
            }
            return true;
        }
        for (whole, part) in [(left, right), (right, left)] {
            if let Some(way) = self.classes.inside(whole, part) {
                for (a, b) in way {
                    self.classes.explain(a, b, premises);
                }
                return true;
            }
        }
        let forms = [left, right].map(|node| self.classes.form(node));
        let [Some(one), Some(other)] = forms else {
            return false;
        };
        let terms = std::rc::Rc::clone(&self.db.equality.terms.nodes);
        let (a, b) = (&terms[one], &terms[other]);
        let mut pairs = a.1.iter().copied().zip(b.1.iter().copied());
        let differ = a.0 != b.0 || pairs.any(|pair| self.differ(pair, denied, seen, premises));
        if differ {
            self.classes.explain(left, one, premises);
            self.classes.explain(right, other, premises);
        }
        differ
    }
}
