//! R-STEPS-31. [PlaistedGreenbaum1986], [MasinaEtAl2025] §4, eqs.
//! (9–10) and mutual exclusion. One-way labels for both signs.
//! Assigning each label the truth of its signed formula extends any
//! model. Steps also labels atoms and credits only source assertions.
//! A two-way gate for A ∧ B would let denial of B refute the gate,
//! then use known B to refute A even with no rule connecting them.
use super::*;

#[cfg(test)]
mod tests;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Pair(Lit, Lit);

impl Pair {
    fn flip(self) -> Self {
        Self(self.1, self.0)
    }
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum Node {
    Letter(Lit),
    And(Vec<Pair>),
    Iff(Pair, Pair),
}

pub(super) struct Graph<'a, 'b> {
    nodes: BTreeMap<Node, Pair>,
    next: Lit,
    data: &'b mut Database,
    compiler: &'b Compiler<'a>,
    budget: &'b mut Budget,
}

impl<'a, 'b> Graph<'a, 'b> {
    pub(super) fn new(
        data: &'b mut Database,
        compiler: &'b Compiler<'a>,
        budget: &'b mut Budget,
    ) -> Option<Self> {
        // Old folds may already have allocated labels above the atoms.
        // Every clause is sorted and all literal IDs carry a sign bit.
        budget.charge(data.db.len())?;
        let width = data
            .db
            .iter()
            .filter_map(|r| r.clause.last())
            .max()
            .map_or(Some(0), |v| (v | 1).checked_add(1))?;
        Some(Self {
            nodes: BTreeMap::new(),
            next: width.max(compiler.atoms().checked_mul(2)?),
            data,
            compiler,
            budget,
        })
    }

    pub(super) fn install(
        &mut self,
        formulas: &[&Formula<'a>],
        goal: &Formula<'a>,
        reason: &Formula<'a>,
        prefix: usize,
        supplied: bool,
        intrinsic: bool,
    ) -> Option<()> {
        let citation = self.part(reason)?;
        let mut marked = false;
        for (i, f) in formulas.iter().enumerate() {
            let pair = self.part(f)?;
            let source = self.data.inputs[i];
            // Extra discharged partners may support a line, never
            // stand in for a missing earlier citation.
            let credit = !marked
                && pair == citation
                && (source.is_none() || !supplied && source.is_some_and(|id| id < prefix));
            marked |= credit;
            self.assertion(pair.0, source, credit)?;
        }
        if intrinsic && !marked {
            self.assertion(citation.0, None, true)?;
        }
        // Denying any distributed goal clause entails denial of the
        // whole goal. Keep it available even for tautological goals.
        let denied = self.part(goal)?.1;
        self.emit(vec![denied])
    }
}

impl<'a> Graph<'a, '_> {
    fn emit(&mut self, mut clause: Clause) -> Option<()> {
        self.budget.generated(clause.len())?;
        self.budget
            .charge(clause.len().checked_mul(index_cost(clause.len()))?)?;
        clause.sort_unstable();
        clause.dedup();
        self.data.db.push(Entry {
            clause,
            sources: vec![],
            marked: false,
        });
        Some(())
    }

    fn assertion(&mut self, lit: Lit, source: Option<usize>, marked: bool) -> Option<()> {
        self.budget.generated(1)?;
        let id = self.data.db.len();
        self.data.origin.resize(id, None);
        self.data.origin.push(source);
        self.data.db.push(Entry {
            clause: vec![lit],
            sources: vec![id],
            marked,
        });
        Some(())
    }

    fn part(&mut self, f: &Formula<'a>) -> Option<Pair> {
        self.budget.charge(1)?;
        match f {
            Formula::Atomic(a) => {
                let id = self.compiler.atom_id(a, self.budget)?;
                self.node(Node::Letter(id))
            }
            Formula::Not(body) => Some(self.part(body)?.flip()),
            Formula::False => Some(self.node(Node::And(vec![]))?.flip()),
            Formula::Implies(a, b) => {
                let left = self.part(a)?;
                let right = self.part(b)?;
                Some(self.join(vec![left, right.flip()])?.flip())
            }
            Formula::And(xs) | Formula::Or(xs) => {
                let disj = matches!(f, Formula::Or(_));
                let mut parts = vec![];
                for x in xs {
                    let p = self.part(x)?;
                    parts.push(if disj { p.flip() } else { p });
                }
                let p = self.join(parts)?;
                Some(if disj { p.flip() } else { p })
            }
            Formula::Iff(a, b) => {
                let x = self.part(a)?;
                let y = self.part(b)?;
                let inverse = (x.0 > x.1) ^ (y.0 > y.1);
                let x = x.min(x.flip());
                let y = y.min(y.flip());
                let p = self.node(Node::Iff(x.min(y), x.max(y)))?;
                Some(if inverse { p.flip() } else { p })
            }
        }
    }

    fn join(&mut self, mut xs: Vec<Pair>) -> Option<Pair> {
        self.budget
            .charge(xs.len().checked_mul(index_cost(xs.len()))?)?;
        xs.sort_unstable();
        xs.dedup();
        if let [x] = xs.as_slice() {
            return Some(*x);
        }
        self.node(Node::And(xs))
    }

    // Pair(yes, no) holds distinct labels, never opposite literals of
    // one variable. Only a source can assert either sign from outside.
    fn node(&mut self, node: Node) -> Option<Pair> {
        let size = match &node {
            Node::And(xs) => xs.len() + 1,
            _ => 2,
        };
        self.budget
            .charge(size.checked_mul(index_cost(self.nodes.len()))?)?;
        if let Some(&id) = self.nodes.get(&node) {
            return Some(id);
        }
        let key = Pair(self.next, self.next.checked_add(2)?);
        self.next = self.next.checked_add(4)?;
        let Pair(yes, no) = key;
        self.emit(vec![yes ^ 1, no ^ 1])?;
        match &node {
            Node::Letter(lit) => {
                self.emit(vec![yes ^ 1, *lit])?;
                self.emit(vec![no ^ 1, *lit ^ 1])?;
            }
            Node::And(xs) => {
                let mut negative = vec![no ^ 1];
                for x in xs {
                    self.emit(vec![yes ^ 1, x.0])?;
                    negative.push(x.1);
                }
                self.emit(negative)?;
            }
            Node::Iff(x, y) => {
                self.emit(vec![yes ^ 1, x.1, y.0])?;
                self.emit(vec![yes ^ 1, x.0, y.1])?;
                self.emit(vec![no ^ 1, x.0, y.0])?;
                self.emit(vec![no ^ 1, x.1, y.1])?;
            }
        }
        self.nodes.insert(node, key);
        Some(key)
    }
}

fn index_cost(n: usize) -> usize {
    (n | 1).ilog2() as usize + 2
}
