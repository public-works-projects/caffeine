//! What forms say of equations. Every conclusion is again a clause that is
//! true by form, with the equations that led to it.
use super::*;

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
    pub(super) fn clash(&mut self, marks: bool) {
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
            let left = self.classes.limit.saturating_sub(self.classes.work);
            self.classes.clashing(left)
        } else {
            vec![]
        };
        for (one, other) in pairs {
            self.classes.work += 1;
            if self.classes.spent() {
                return;
            }
            let mut premises = BTreeSet::new();
            if self.classes.explain_marked(one, other, &mut premises) {
                self.found.push(premises.into_iter().map(|l| !l).collect());
            }
        }
    }

    // A value that would be a part of itself.
    pub(super) fn circle(&mut self, marks: bool) {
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
                if self.classes.spent() {
                    return;
                }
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
    pub(super) fn differing(&mut self, wanted: &BTreeMap<Vec<usize>, Vec<Row>>) {
        if self.db.forms.is_empty() {
            return;
        }
        let mut denied = BTreeMap::new();
        for row in self
            .db
            .equality
            .atoms
            .iter()
            .filter(|row| row.1.text() == EQUALS)
        {
            if self.state.level(!row.0) < NEVER {
                let old = denied.entry(self.key(row).1).or_insert(row);
                if self.state.level(!row.0) < self.state.level(!old.0) {
                    *old = row;
                }
            }
        }
        for row in wanted.values().flatten() {
            if self.classes.spent() {
                return;
            }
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
            let ends = (Symbol::sign(EQUALS), vec![left, right]);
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
