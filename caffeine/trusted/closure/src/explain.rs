//! For the finder: which terms the equations of a page join, and by what
//! steps. Read-only. A proof written from this is judged like any other.
use crate::{Classes, Node, Terms};
use caffeine_language::forms::Forms;
use caffeine_language::syntax::Term;
use caffeine_language::types::{Name, Symbol};
use std::collections::BTreeSet;
use std::rc::Rc;

/// The terms of a page, each with a number, and the data types of the file.
#[derive(Clone, Default)]
pub struct Written<'a> {
    terms: Terms<'a>,
    forms: Rc<Forms<'a>>,
}

impl<'a> Written<'a> {
    pub fn new(forms: Rc<Forms<'a>>) -> Self {
        let terms = Terms::default();
        Self { terms, forms }
    }

    pub fn add<N: Name<'a>>(&mut self, term: &Term<'a, N>) -> usize {
        self.terms.add(&worded(term))
    }
}

// The finder knows no type with parameters. So here a word says it all.
fn worded<'a, N: Name<'a>>(term: &Term<'a, N>) -> Term<'a> {
    let args = term.args.as_ref();
    Term {
        name: Symbol::plain(term.name.text()),
        args: args.map(|args| args.iter().map(worded).collect()),
        short: None,
    }
}

/// These terms with some equations between them.
pub struct Joined<'a>(Classes<'a, usize>);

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
        let equations = equations.map(|(i, &(price, left, right))| (price, i, left, right));
        let equations: Vec<_> = equations.collect();
        Self(Classes::new(
            &terms.terms,
            &equations,
            &terms.forms,
            usize::MAX,
        ))
    }

    /// The term equal to this one that is written in a form.
    pub fn form(&self, term: usize) -> Option<usize> {
        self.0.form(term)
    }

    /// Equal pairs that no values can meet: two different forms, or a value
    /// that would be a part of itself.
    pub fn impossible(&self) -> Vec<Vec<Pair>> {
        let before = self.0.links.len();
        let clashing = self
            .0
            .clashing(usize::MAX)
            .into_iter()
            .map(|ends| vec![ends]);
        let all = clashing.chain(self.0.circles.iter().cloned());
        let pair = |ends| Pair { ends, before };
        all.map(|ends| ends.into_iter().map(pair).collect())
            .collect()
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
                Some(lit) => Why::Equation(lit),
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
