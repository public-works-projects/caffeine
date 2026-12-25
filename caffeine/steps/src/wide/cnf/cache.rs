//! Cache signed compilation within one proof. Exact connective trees
//! and the current attempt's literal numbers determine the result.
//! The cache carries no scope, witness, mark or propagation state.
use super::*;
use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

#[derive(Clone, Default)]
pub(crate) struct Cache(Rc<RefCell<Memo>>);

#[derive(Default)]
struct Memo {
    rows: HashMap<Shape, Cnf>,
    plans: HashMap<Shape, Rc<fold::Names>>,
    weight: usize,
}

#[derive(PartialEq, Eq, Hash)]
pub(in crate::wide) struct Shape {
    positive: bool,
    tokens: Vec<Token>,
}

#[derive(PartialEq, Eq, Hash)]
enum Token {
    Literal(Lit),
    False,
    Not,
    And(usize),
    Or(usize),
    Implies,
    Iff,
}

impl<'a> Compiler<'a> {
    pub(in crate::wide) fn with_cache(cache: Cache) -> Self {
        Self {
            cache: Some(cache),
            ..Self::default()
        }
    }

    pub(super) fn memoized(
        &mut self,
        formula: &Formula<'a>,
        positive: bool,
        budget: &mut Budget,
    ) -> Option<Cnf> {
        let Some(cache) = self.cache.clone() else {
            return self.distribute(formula, positive, budget);
        };
        let shape = self.shape(formula, positive, budget)?;
        if let Some(key) = &shape {
            let memo = cache.0.borrow();
            if let Some(cnf) = memo.rows.get(key) {
                budget.charge(weight(cnf))?;
                return Some(cnf.clone());
            }
        }
        let cnf = self.distribute(formula, positive, budget)?;
        if let Some(shape) = shape {
            cache.insert(shape, &cnf);
        }
        Some(cnf)
    }

    pub(in crate::wide) fn shape(
        &self,
        formula: &Formula<'a>,
        positive: bool,
        budget: &mut Budget,
    ) -> Option<Option<Shape>> {
        let mut tokens = vec![];
        if !self.tokens(formula, &mut tokens, budget)? {
            return Some(None);
        }
        Some(Some(Shape { positive, tokens }))
    }

    fn tokens(
        &self,
        f: &Formula<'a>,
        tokens: &mut Vec<Token>,
        budget: &mut Budget,
    ) -> Option<bool> {
        budget.charge(1)?;
        let children = match f {
            Formula::Atomic(a) => {
                let Some(lit) = self.atoms.probe(a, budget)? else {
                    return Some(false);
                };
                tokens.push(Token::Literal(lit));
                return Some(true);
            }
            Formula::False => {
                tokens.push(Token::False);
                return Some(true);
            }
            Formula::Not(body) => {
                tokens.push(Token::Not);
                return self.tokens(body, tokens, budget);
            }
            Formula::And(children) => {
                tokens.push(Token::And(children.len()));
                children
            }
            Formula::Or(children) => {
                tokens.push(Token::Or(children.len()));
                children
            }
            Formula::Implies(a, b) | Formula::Iff(a, b) => {
                tokens.push(if matches!(f, Formula::Iff(..)) {
                    Token::Iff
                } else {
                    Token::Implies
                });
                return Some(self.tokens(a, tokens, budget)? && self.tokens(b, tokens, budget)?);
            }
        };
        for child in children {
            if !self.tokens(child, tokens, budget)? {
                return Some(false);
            }
        }
        Some(true)
    }
}

impl Cache {
    pub(in crate::wide) fn plan(&self, key: &Shape) -> Option<Rc<fold::Names>> {
        self.0.borrow().plans.get(key).cloned()
    }

    pub(in crate::wide) fn remember_plan(&self, shape: Shape, names: &fold::Names, weight: usize) {
        let mut memo = self.0.borrow_mut();
        let cost = 1 + shape.tokens.len() + weight;
        if cost <= 1_048_576 - memo.weight {
            memo.weight += cost;
            memo.plans.insert(shape, Rc::new(names.clone()));
        }
    }

    fn insert(&self, shape: Shape, cnf: &Cnf) {
        let mut memo = self.0.borrow_mut();
        let cost = shape.tokens.len().saturating_add(weight(cnf));
        if cost <= 1_048_576 - memo.weight {
            memo.weight += cost;
            memo.rows.insert(shape, cnf.clone());
        }
    }
}

fn weight(cnf: &Cnf) -> usize {
    1 + cnf.iter().map(|clause| 1 + clause.len()).sum::<usize>()
}
