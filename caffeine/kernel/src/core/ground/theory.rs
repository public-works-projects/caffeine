use super::{Budget, Checked, FALSE, Id, Node, Problem, TRUE};
use std::collections::BTreeMap;

struct Classes(Vec<Id>);

impl Classes {
    fn find(&self, id: Id) -> Id {
        self.0[id]
    }

    fn merge(&mut self, a: Id, b: Id, budget: &mut Budget) -> Checked<bool> {
        let a = self.find(a);
        let b = self.find(b);
        if a == b {
            return Ok(false);
        }
        budget.spend(self.0.len())?;
        for class in &mut self.0 {
            if *class == b {
                *class = a;
            }
        }
        Ok(true)
    }
}

impl Problem<'_> {
    pub(super) fn conflict(
        &self,
        assignment: &[Option<bool>],
        budget: &mut Budget,
    ) -> Checked<bool> {
        let mut classes = Classes((0..self.terms.len()).collect());
        for (id, value) in assignment.iter().enumerate() {
            if let Some(value) = value {
                classes.merge(id, if *value { TRUE } else { FALSE }, budget)?;
                if *value && let Node::Eq(a, b) = self.terms[id].1 {
                    classes.merge(a, b, budget)?;
                }
            }
        }
        loop {
            if classes.find(TRUE) == classes.find(FALSE)
                || self.disequality_conflict(&classes, assignment)
            {
                return Ok(true);
            }
            let Some(changed) = self.congruence_round(&mut classes, budget)? else {
                return Ok(true);
            };
            if !changed {
                return self.constructor_cycle(&classes, budget);
            }
        }
    }

    fn disequality_conflict(&self, classes: &Classes, assignment: &[Option<bool>]) -> bool {
        self.terms.iter().zip(assignment).any(|((_, node, _), sign)| {
            matches!(node, Node::Eq(a, b) if *sign == Some(false) && classes.find(*a) == classes.find(*b))
        })
    }

    // [NelsonOppen1980] G. Nelson and D. Oppen, Fast Decision Procedures
    // Based on Congruence Closure (1980), §§2–3. The bounded pass rescans
    // signatures with explicit class representatives and has sorted nodes.
    // [BarrettEtAl2007] Barrett, Shikanian and Tinelli, An Abstract Decision
    // Procedure for a Theory of Inductive Data Types (2007), §3.3, pp. 10–11.
    // It adds Decompose, Clash and Cycle on the existing constructor terms.
    fn congruence_round(
        &self,
        classes: &mut Classes,
        budget: &mut Budget,
    ) -> Checked<Option<bool>> {
        let mut signatures = BTreeMap::new();
        let mut constructors = BTreeMap::new();
        let mut changed = false;
        budget.spend(self.terms.len())?;
        for (id, (sort, node, _)) in self.terms.iter().enumerate() {
            let Node::App(name, args, constructor) = node else {
                continue;
            };
            budget.spend(args.len())?;
            let signature = (
                sort,
                name,
                args.iter()
                    .map(|arg| classes.find(*arg))
                    .collect::<Vec<_>>(),
            );
            if let Some(other) = signatures.insert(signature, id) {
                changed |= classes.merge(id, other, budget)?;
            }
            if *constructor
                && let Some((other, fields)) = constructors.insert(classes.find(id), (name, args))
            {
                if other != name {
                    return Ok(None);
                }
                for (&a, &b) in args.iter().zip(fields) {
                    changed |= classes.merge(a, b, budget)?;
                }
            }
        }
        Ok(Some(changed))
    }

    fn constructor_cycle(&self, classes: &Classes, budget: &mut Budget) -> Checked<bool> {
        budget.spend(self.terms.len())?;
        let mut edges = vec![Vec::new(); self.terms.len()];
        let mut incoming = vec![0; self.terms.len()];
        for (id, (_, node, _)) in self.terms.iter().enumerate() {
            if let Node::App(_, args, true) = node {
                budget.spend(args.len())?;
                for &arg in args {
                    let field = classes.find(arg);
                    edges[classes.find(id)].push(field);
                    incoming[field] += 1;
                }
            }
        }
        let mut ready: Vec<_> = (0..edges.len()).filter(|&id| incoming[id] == 0).collect();
        let mut removed = 0;
        while let Some(id) = ready.pop() {
            removed += 1;
            for &field in &edges[id] {
                incoming[field] -= 1;
                if incoming[field] == 0 {
                    ready.push(field);
                }
            }
        }
        Ok(removed != edges.len())
    }
}
