//! [NieuwenhuisOliveras2005] §3. What the known equations add, with each
//! step written out: a chain of equations, equal arguments, or one atom
//! carried to another.
use super::refute::Refute;
use super::things::{Lit, Thing};
use caffeine_language::types::Symbol;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

struct Terms {
    all: BTreeSet<Lit>,
    // The known equations at each term, with the other side.
    links: BTreeMap<Lit, Vec<(Lit, Lit)>>,
    class: BTreeMap<Lit, Lit>,
}

pub(super) fn close(row: &mut Refute) {
    let mut atoms = vec![];
    let mut terms = BTreeSet::new();
    for lit in row.formulas().collect::<Vec<_>>() {
        let args = match row.things.get(lit) {
            Thing::Equal(left, right) => vec![*left, *right],
            Thing::Atom(_, args) => args.clone(),
            _ => continue,
        };
        args.iter().for_each(|&arg| below(row, arg, &mut terms));
        atoms.push((lit, args));
    }
    let equation = |lit: Lit, row: &Refute| matches!(row.things.get(lit), Thing::Equal(..));
    if !atoms.iter().any(|atom| equation(atom.0, row)) {
        return;
    }
    let mut terms = Terms {
        all: terms,
        links: BTreeMap::new(),
        class: BTreeMap::new(),
    };
    for (lit, args) in &atoms {
        if equation(*lit, row) && row.is(*lit) == Some(true) {
            terms.link(*lit, args[0], args[1]);
        }
    }
    while terms.congruent(row) {}
    for (lit, args) in &atoms {
        if equation(*lit, row) && row.is(*lit) != Some(true) && terms.same(args[0], args[1]) {
            let links = terms.path(args[0], args[1]);
            chain(row, *lit, links);
        }
    }
    terms.carry(row, &atoms);
}

fn below(row: &Refute, term: Lit, out: &mut BTreeSet<Lit>) {
    if out.insert(term)
        && let Thing::Term(_, args) = row.things.get(term)
    {
        args.iter().for_each(|&arg| below(row, arg, out));
    }
}

fn step(row: &mut Refute, kind: &str, lit: Lit, about: &[Lit], by: &[Lit], more: Option<Lit>) {
    let mut text = format!("{kind} {lit}");
    for word in about.iter().chain(by) {
        text += &format!(" {word}");
    }
    let premises = by.iter().copied().filter(|&e| e != 0).chain(more);
    row.know(lit, text, premises.collect());
}

fn chain(row: &mut Refute, lit: Lit, links: Vec<Lit>) {
    step(row, "chain", lit, &[lit], &links, None);
}

impl Terms {
    fn class(&self, term: Lit) -> Lit {
        self.class.get(&term).copied().unwrap_or(term)
    }

    fn same(&self, left: Lit, right: Lit) -> bool {
        self.class(left) == self.class(right)
    }

    fn link(&mut self, equation: Lit, left: Lit, right: Lit) {
        self.links.entry(left).or_default().push((equation, right));
        self.links.entry(right).or_default().push((equation, left));
        let (old, new) = (self.class(left), self.class(right));
        for &term in &self.all {
            if self.class(term) == old {
                self.class.insert(term, new);
            }
        }
    }

    // The fewest equations that lead from one term to another.
    fn path(&self, from: Lit, to: Lit) -> Vec<Lit> {
        let mut before = BTreeMap::from([(from, (0, from))]);
        let mut next = VecDeque::from([from]);
        while let Some(term) = next.pop_front() {
            for &(equation, other) in self.links.get(&term).into_iter().flatten() {
                before.entry(other).or_insert_with(|| {
                    next.push_back(other);
                    (equation, term)
                });
            }
        }
        let mut path = vec![];
        let mut at = to;
        while at != from {
            let (equation, term) = before[&at];
            path.push(equation);
            at = term;
        }
        path.reverse();
        path
    }

    // One known equation for each pair of arguments, or 0 for one term.
    fn joined(&self, row: &mut Refute, left: &[Lit], right: &[Lit]) -> Vec<Lit> {
        let pairs = left.iter().zip(right);
        let pairs = pairs.map(|(&a, &b)| match self.path(a, b)[..] {
            [] => 0,
            [only] => only,
            ref links => {
                let whole = row.things.equal(a, b);
                chain(row, whole, links.to_vec());
                whole
            }
        });
        pairs.collect()
    }

    // Join two terms with one head and equal arguments.
    fn congruent(&mut self, row: &mut Refute) -> bool {
        let mut seen = BTreeMap::new();
        for &term in &self.all {
            let Thing::Term(name, args) = row.things.get(term) else {
                continue;
            };
            let classes: Vec<_> = args.iter().map(|&arg| self.class(arg)).collect();
            let (first, own) = seen
                .entry((name.clone(), classes))
                .or_insert_with(|| (term, args.clone()));
            if !self.same(*first, term) {
                let (first, own, args) = (*first, own.clone(), args.clone());
                let by = self.joined(row, &own, &args);
                let whole = row.things.equal(first, term);
                step(row, "cong", whole, &[whole], &by, None);
                self.link(whole, first, term);
                return true;
            }
        }
        false
    }

    // An atom settles every atom with equal arguments, true or false.
    fn carry(&self, row: &mut Refute, atoms: &[(Lit, Vec<Lit>)]) {
        let mut groups = BTreeMap::<_, Vec<_>>::new();
        for (lit, args) in atoms {
            let name = match row.things.get(*lit) {
                Thing::Atom(name, _) => name.clone(),
                _ => Symbol::sign("="),
            };
            let classes: Vec<_> = args.iter().map(|&arg| self.class(arg)).collect();
            groups
                .entry((name, classes))
                .or_default()
                .push((*lit, args));
        }
        for group in groups.into_values() {
            let Some(&(from, own)) = group.iter().find(|atom| row.is(atom.0).is_some()) else {
                continue;
            };
            let sign = if row.is(from) == Some(true) { 1 } else { -1 };
            for (to, args) in group {
                if row.is(sign * to) != Some(true) {
                    let by = self.joined(row, own, args);
                    let about = [sign * from, sign * to];
                    step(row, "same", sign * to, &about, &by, Some(sign * from));
                }
            }
        }
    }
}
