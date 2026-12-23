//! [DarvasMehtaRudich2008], §3.1, Fig. 4. Both decisive truth values are
//! classical conditions. The bounded proof treats opaque atoms independently.
use std::collections::HashMap;

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(super) struct Gate(usize, bool);

impl Gate {
    pub(super) const TRUE: Self = Self(0, false);
    pub(super) const FALSE: Self = Self(0, true);

    pub(super) fn not(self) -> Self {
        Self(self.0, !self.1)
    }

    pub(super) fn fixed(self) -> bool {
        self.0 == 0
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Truth {
    pub(super) yes: Gate,
    pub(super) no: Gate,
}

impl Truth {
    pub(super) fn not(self) -> Self {
        Self {
            yes: self.no,
            no: self.yes,
        }
    }
}

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
pub(super) enum Atom {
    Equal(usize, usize),
    Less(usize, usize),
    Value(usize),
}

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
enum Node {
    True,
    Atom(Atom),
    And(Gate, Gate),
}

pub(super) struct Logic {
    nodes: Vec<Node>,
    ids: HashMap<Node, usize>,
    fuel: usize,
}

impl Default for Logic {
    fn default() -> Self {
        Self {
            nodes: vec![Node::True],
            ids: HashMap::new(),
            fuel: 40_000,
        }
    }
}

impl Logic {
    fn intern(&mut self, node: Node) -> Gate {
        let index = self.ids.entry(node).or_insert_with(|| {
            let index = self.nodes.len();
            self.nodes.push(node);
            index
        });
        Gate(*index, false)
    }

    pub(super) fn atom(&mut self, atom: Atom) -> Gate {
        self.intern(Node::Atom(atom))
    }

    pub(super) fn and(&mut self, a: Gate, b: Gate) -> Gate {
        match (a, b) {
            (Gate::FALSE, _) | (_, Gate::FALSE) => Gate::FALSE,
            (Gate::TRUE, _) => b,
            (_, Gate::TRUE) => a,
            _ if a == b => a,
            _ if a == b.not() => Gate::FALSE,
            _ => self.intern(Node::And(a.min(b), a.max(b))),
        }
    }

    pub(super) fn or(&mut self, a: Gate, b: Gate) -> Gate {
        self.and(a.not(), b.not()).not()
    }

    pub(super) fn defined(&mut self, truth: Truth) -> Gate {
        self.or(truth.yes, truth.no)
    }

    pub(super) fn restrict(&mut self, domain: Gate, atom: Gate) -> Truth {
        Truth {
            yes: self.and(domain, atom),
            no: self.and(domain, atom.not()),
        }
    }

    pub(super) fn tautology(&mut self, gate: Gate) -> Result<bool, ()> {
        if gate.fixed() {
            return Ok(gate == Gate::TRUE);
        }
        let mut assigned = vec![None; self.nodes.len()];
        self.covers(gate, &mut assigned, 0)
    }

    fn covers(
        &mut self,
        gate: Gate,
        assigned: &mut [Option<bool>],
        decisions: usize,
    ) -> Result<bool, ()> {
        match self.eval(gate, assigned, 0)? {
            Evaluation::Known(value) => Ok(value),
            Evaluation::Pending(atom) => {
                if decisions == 18 {
                    return Err(());
                }
                assigned[atom] = Some(false);
                let low = self.covers(gate, assigned, decisions + 1)?;
                assigned[atom] = Some(true);
                let covered = low && self.covers(gate, assigned, decisions + 1)?;
                assigned[atom] = None;
                Ok(covered)
            }
        }
    }

    fn eval(
        &mut self,
        gate: Gate,
        values: &[Option<bool>],
        depth: usize,
    ) -> Result<Evaluation, ()> {
        self.fuel = self.fuel.checked_sub(1).ok_or(())?;
        if depth == 160 {
            return Err(());
        }
        let value = match self.nodes[gate.0] {
            Node::True => Evaluation::Known(true),
            Node::Atom(_) => values[gate.0].map_or(Evaluation::Pending(gate.0), Evaluation::Known),
            Node::And(a, b) => match self.eval(a, values, depth + 1)? {
                Evaluation::Known(false) => Evaluation::Known(false),
                Evaluation::Known(true) => self.eval(b, values, depth + 1)?,
                pending => match self.eval(b, values, depth + 1)? {
                    Evaluation::Known(false) => Evaluation::Known(false),
                    _ => pending,
                },
            },
        };
        Ok(match value {
            Evaluation::Known(bit) => Evaluation::Known(bit != gate.1),
            pending => pending,
        })
    }
}

enum Evaluation {
    Known(bool),
    Pending(usize),
}
