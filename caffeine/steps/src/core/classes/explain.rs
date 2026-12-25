//! For the finder: which terms the equations of a page join, and by what
//! steps. Read-only. A proof written from this is judged like any other.
use super::super::letters::Lit;
use super::{Classes, Node, Terms};
use crate::forms::Forms;
use crate::syntax::Term;
use std::collections::BTreeSet;

/// The terms of a page, each with a number.
#[derive(Default)]
pub struct Written<'a>(Terms<'a>);

impl<'a> Written<'a> {
    pub fn add(&mut self, term: &Term<'a>) -> usize {
        self.0.add(term)
    }
}

/// These terms with some equations between them.
pub struct Joined<'a>(Classes<'a>);

/// Why the two terms of a step are equal.
#[derive(Clone)]
pub enum Why {
    /// The equation with this number.
    Equation(usize),
    /// Their arguments are, in pairs.
    Arguments(Vec<Pair>),
}

/// Two equal terms, to be explained by the steps before this one.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Pair {
    pub ends: (usize, usize),
    before: usize,
}

/// One step of a chain, from this term to the next.
#[derive(Clone)]
pub struct Step {
    pub from: usize,
    pub why: Why,
}

impl<'a> Joined<'a> {
    /// Equations in the order of their price, which comes first. A chain
    /// uses a dear one only where the cheaper ones do not join its ends.
    pub fn new(terms: &Written<'a>, equations: &[(usize, usize, usize)]) -> Self {
        let equations = equations.iter().enumerate();
        let equations =
            equations.map(|(i, &(price, left, right))| (price, Lit::at(i), left, right));
        let equations: Vec<_> = equations.collect();
        Self(Classes::new(&terms.0, &equations, &Forms::default()))
    }

    pub fn work(&self) -> usize {
        self.0.work
    }

    /// The two as a pair, if they are equal.
    pub fn pair(&self, left: usize, right: usize) -> Option<Pair> {
        (self.0.class(left) == self.0.class(right)).then_some(Pair {
            ends: (left, right),
            before: self.0.links.len(),
        })
    }

    /// The shortest chain from the first term to the second.
    pub fn steps(&mut self, pair: Pair) -> Vec<Step> {
        let (mut from, to): (Node, Node) = pair.ends;
        let mut steps = vec![];
        if from == to {
            return steps;
        }
        for id in self.0.path(from, to, pair.before).into_iter().rev() {
            let [left, right] = self.0.links[id].ends;
            let forwards = left == from;
            let why = match self.0.links[id].equation {
                Some(lit) => Why::Equation(lit.index()),
                None => {
                    let pairs = self.0.causes(id).into_iter();
                    let pairs = pairs.filter(|(a, b)| a != b);
                    let turned = |(a, b)| if forwards { (a, b) } else { (b, a) };
                    let pairs = pairs.map(|ends| Pair {
                        ends: turned(ends),
                        before: id,
                    });
                    Why::Arguments(pairs.collect())
                }
            };
            steps.push(Step { from, why });
            from = if forwards { right } else { left };
        }
        steps
    }

    /// All equations that these pairs rest on, in the order of the chains.
    pub fn equations(&mut self, pairs: &[Pair]) -> Vec<usize> {
        let mut found = vec![];
        let mut seen = BTreeSet::new();
        let mut todo = vec![Why::Arguments(pairs.to_vec())];
        while let Some(why) = todo.pop() {
            match why {
                Why::Equation(id) if !found.contains(&id) => found.push(id),
                Why::Equation(_) => {}
                Why::Arguments(pairs) => {
                    let mut next = vec![];
                    for pair in pairs {
                        if seen.insert(pair) {
                            next.extend(self.steps(pair).into_iter().map(|step| step.why));
                        }
                    }
                    todo.extend(next.into_iter().rev());
                }
            }
        }
        found
    }
}
