//! Local derivation: congruence read backwards. P(a) and not P(b) refute
//! a = b when all other arguments are equal. Only written equations are
//! asked for, so this makes no new terms.
use super::*;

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

impl<'e, 'a> Closure<'e, 'a> {
    pub(super) fn separate(&mut self) {
        let db = self.db;
        let mut wanted = BTreeMap::<_, Vec<Row>>::new();
        for row in db
            .equality
            .atoms
            .iter()
            .filter(|row| row.1.text() == EQUALS)
        {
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
                holding.entry(&row.1).or_default().push(row);
            }
        }
        let mut best = Best::new();
        self.differing(&wanted);
        for no in &db.equality.atoms {
            if self.state.level(!no.0) == NEVER {
                continue;
            }
            if self.classes.spent() {
                return;
            }
            if no.1.text() == EQUALS {
                self.apart(None, no, vec![(no.2[0], no.2[1])], &wanted, &mut best);
                continue;
            }
            for yes in holding.get(&no.1).into_iter().flatten() {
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
                if self.classes.spent() {
                    return;
                }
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
        self.pairs(&(row.0, Symbol::sign(EQUALS), vec![gap.0, gap.1]), row)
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
