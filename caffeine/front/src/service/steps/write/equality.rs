//! R-STEPS-WRITER-02. Typed source terms only, including subterms in
//! still-blocked rules. The proof forest contains no speculative equations.
//! Every congruence edge gets a Steps derivation before it becomes usable.
use super::{Proof, Result, forest::Forest};
use caffeine_steps::inspection::{Atom, Term};
use std::collections::BTreeMap;

struct Node {
    name: String,
    args: Option<Vec<usize>>,
    text: String,
}

enum Shape {
    Equation(usize, usize),
    Predicate(String, Vec<usize>),
}

#[derive(Default)]
pub(super) struct Pool {
    pub(super) structural: Vec<super::Line>,
    pub(super) demands: std::collections::BTreeSet<String>,
    retained: usize,
    ids: BTreeMap<String, usize>,
    nodes: Vec<Node>,
    atoms: BTreeMap<String, Shape>,
}

impl Pool {
    // Steps rejects local names that collide with declared symbols, so
    // canonical text also distinguishes parameters from bare nullary calls.
    fn intern(&mut self, term: &Term) -> Result<usize> {
        let text = term.to_string();
        if let Some(&id) = self.ids.get(&text) {
            return Ok(id);
        }
        // An instance can repeat a long name at many depths. Charge both
        // copies of every distinct rendered subterm before retaining it.
        self.reserve(2 * text.len())?;
        let args = term
            .args
            .as_ref()
            .map(|args| self.children(args))
            .transpose()?;
        let id = self.nodes.len();
        self.ids.insert(text.clone(), id);
        self.nodes.push(Node {
            name: term.name.into(),
            args,
            text,
        });
        Ok(id)
    }

    fn children(&mut self, args: &[Term]) -> Result<Vec<usize>> {
        args.iter().map(|t| self.intern(t)).collect()
    }

    pub fn reserve(&mut self, bytes: usize) -> Result<()> {
        self.retained += bytes;
        if self.retained > 4 * 1024 * 1024 {
            return Err("The writer reached its term storage limit".into());
        }
        Ok(())
    }

    pub fn record(&mut self, atom: &Atom) -> Result<()> {
        let key = atom.to_string();
        self.reserve(key.len())?;
        if self.atoms.contains_key(&key) {
            return Ok(());
        }
        let shape = match atom {
            Atom::Equal(a, b) | Atom::Is(a, b) => Shape::Equation(self.intern(a)?, self.intern(b)?),
            Atom::Predicate(p) => Shape::Predicate(
                p.name.into(),
                self.children(p.args.as_deref().unwrap_or_default())?,
            ),
        };
        self.atoms.insert(key, shape);
        Ok(())
    }

    pub fn extend(&self, proof: &mut Proof, goal: &str, wanted: &[&str]) -> Result<()> {
        let mut forest = Forest::new(self.nodes.len());
        for (key, shape) in &self.atoms {
            proof.work.spend(1)?;
            if let Shape::Equation(a, b) = shape
                && proof.known.contains(key)
            {
                forest.link(*a, *b);
            }
        }
        let mut session = Session {
            pool: self,
            forest,
            proof,
        };
        // Direct paths, reflexivity or transport can already finish.
        session.supply(goal)?;
        if session.proof.known.contains(goal) {
            return Ok(());
        }
        session.saturate(goal)?;
        if !session.proof.known.contains(goal) {
            session.supply(goal)?;
        }
        for &target in wanted {
            if session.proof.known.contains(goal) {
                break;
            }
            if !session.proof.known.contains(target) {
                session.supply(target)?;
            }
        }
        Ok(())
    }
}

struct Session<'a, 't> {
    pool: &'a Pool,
    forest: Forest,
    proof: &'a mut Proof<'t>,
}

impl Session<'_, '_> {
    fn saturate(&mut self, goal: &str) -> Result<()> {
        loop {
            let mut seen = BTreeMap::new();
            let mut merged = false;
            for (id, node) in self.pool.nodes.iter().enumerate() {
                self.proof.work.spend(1)?;
                let Some(args) = &node.args else { continue };
                let key = (&node.name, self.classes(args)?);
                if let Some(&other) = seen.get(&key) {
                    if self.forest.root(other) != self.forest.root(id) {
                        self.congruence(other, id)?;
                        self.forest.link(other, id);
                        if self.proof.known.contains(goal) {
                            return Ok(());
                        }
                        merged = true;
                    }
                } else {
                    seen.insert(key, id);
                }
            }
            if !merged {
                return Ok(());
            }
        }
    }

    fn classes(&mut self, args: &[usize]) -> Result<Vec<usize>> {
        self.proof.work.spend(args.len())?;
        Ok(args.iter().map(|&id| self.forest.root(id)).collect())
    }

    fn supply(&mut self, target: &str) -> Result<()> {
        match self.pool.atoms.get(target) {
            Some(Shape::Equation(a, b)) if self.forest.root(*a) == self.forest.root(*b) => {
                self.equate(*a, *b)?;
            }
            Some(Shape::Predicate(name, args)) => {
                let classes = self.classes(args)?;
                for (key, shape) in &self.pool.atoms {
                    self.proof.work.spend(1)?;
                    if let Shape::Predicate(p, from) = shape
                        && p == name
                        && self.proof.known.contains(key)
                        && self.classes(from)? == classes
                    {
                        self.transport(name, from, args, None)?;
                        break;
                    }
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn equation(&self, a: usize, b: usize) -> String {
        format!("{} = {}", self.pool.nodes[a].text, self.pool.nodes[b].text)
    }

    fn congruence(&mut self, a: usize, b: usize) -> Result<()> {
        let left = &self.pool.nodes[a];
        let right = &self.pool.nodes[b];
        self.proof.refl(self.equation(a, a))?;
        self.transport(
            &left.name,
            left.args.as_ref().unwrap(),
            right.args.as_ref().unwrap(),
            Some(&left.text),
        )
    }

    // Change disjoint argument slots. When used under equality the fixed
    // left endpoint is the original application. Predicates use no anchor.
    fn transport(
        &mut self,
        name: &str,
        from: &[usize],
        to: &[usize],
        anchor: Option<&str>,
    ) -> Result<()> {
        let mut current = from.to_vec();
        let render = |args: &[usize]| {
            let text = args
                .iter()
                .map(|&i| self.pool.nodes[i].text.as_str())
                .collect::<Vec<_>>()
                .join(", ");
            let call = if args.is_empty() {
                name.into()
            } else {
                format!("{name}({text})")
            };
            match anchor {
                Some(a) => format!("{a} = {call}"),
                None => call,
            }
        };
        let mut prior = render(from);
        for (i, (&a, &b)) in from.iter().zip(to).enumerate() {
            if a == b {
                continue;
            }
            let reverse = self.equation(b, a);
            let reason = if self.proof.known.contains(&reverse) {
                reverse
            } else {
                self.equate(a, b)?
            };
            current[i] = b;
            let next = render(&current);
            self.proof.replace(next.clone(), prior, reason)?;
            prior = next;
        }
        Ok(())
    }

    // Start with a forward edge, then extend both ends. Only a wholly
    // reversed path needs a fresh reflexivity line to reverse its first edge.
    fn equate(&mut self, a: usize, b: usize) -> Result<String> {
        let goal = self.equation(a, b);
        if self.proof.known.contains(&goal) {
            return Ok(goal);
        }
        if a == b {
            self.proof.refl(goal.clone())?;
            return Ok(goal);
        }
        let path = self.forest.path(a, b, &mut self.proof.work)?;
        let i = path.iter().position(|e| e.2).unwrap_or(0);
        let (x, y, forward) = path[i];
        if !forward {
            let seed = self.equation(y, y);
            self.proof.refl(seed.clone())?;
            self.proof
                .replace(self.equation(x, y), seed, self.equation(y, x))?;
        }
        for &(u, v, fwd) in path[..i].iter().rev() {
            let reason = if fwd {
                self.equation(u, v)
            } else {
                self.equation(v, u)
            };
            self.proof
                .replace(self.equation(u, y), self.equation(v, y), reason)?;
        }
        for &(u, v, fwd) in &path[i + 1..] {
            let reason = if fwd {
                self.equation(u, v)
            } else {
                self.equation(v, u)
            };
            self.proof
                .replace(self.equation(a, v), self.equation(a, u), reason)?;
        }
        Ok(goal)
    }
}
