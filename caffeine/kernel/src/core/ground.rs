//! Bounded refutation of quantifier-free Core constraints.
mod datatypes;
mod search;
#[cfg(test)]
mod tests;
mod theory;

use super::{BOOL, EXPRESSION_DEPTH, Env, Kind, Term};
use crate::{GroundAssignment, GroundValue};
use datatypes::Carriers;
use std::collections::BTreeMap;

type Id = usize;
const FALSE: Id = 0;
const TRUE: Id = 1;
const MAX_TERMS: usize = 512;
const LIMIT: &str = "ground check step or term limit exceeded";
type Checked<T> = Result<T, &'static str>;

struct Budget(usize);

impl Budget {
    fn spend(&mut self, units: usize) -> Checked<()> {
        self.0 = self.0.checked_sub(units).ok_or(LIMIT)?;
        Ok(())
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Node<'a> {
    Value(bool),
    Local(&'a str),
    App(&'a str, Vec<Id>, bool),
    Eq(Id, Id),
    Or(Id, Id),
    Imp(Id, Id),
    Ite(Id, Id, Id),
}

#[derive(Clone, Copy)]
struct Lit(Id, bool);

struct Problem<'a> {
    terms: Vec<(&'a str, Node<'a>, Option<&'a Term>)>,
    ids: BTreeMap<(&'a str, Node<'a>), Id>,
    clauses: Vec<Vec<Lit>>,
    partial_datatypes: bool,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Failure {
    Message(&'static str),
    Assignment(GroundAssignment),
}

impl Failure {
    pub(crate) fn message(&self) -> String {
        match self {
            Self::Message(message) => (*message).into(),
            Self::Assignment(assignment) => assignment_message(assignment),
        }
    }
}

impl From<&'static str> for Failure {
    fn from(message: &'static str) -> Self {
        Self::Message(message)
    }
}

/// Replay supplies well-sorted ground instances and keeps calls opaque.
/// Only exhaustion of all branches by sound conflicts proves the goal.
pub(crate) fn refute(env: &Env, facts: &[Term], goal: &Term) -> Result<(), Failure> {
    let mut budget = Budget(1_000_000);
    let mut carriers = Carriers::new(env);
    let mut problem = Problem::new();
    for (formula, sign) in facts.iter().map(|fact| (fact, true)).chain([(goal, false)]) {
        budget.spend(1)?;
        if formula.sort() != BOOL {
            return Err("ground check needs Boolean facts and goal".into());
        }
        let id = problem.lower(&mut carriers, formula, 0, &mut budget)?;
        problem.clauses.push(vec![Lit(id, sign)]);
    }
    carriers.prepare(problem.terms.iter().map(|&(sort, ..)| sort), &mut budget)?;
    problem.exhaustiveness(&carriers, &mut budget)?;
    match problem.search(&mut budget)? {
        None => Ok(()),
        // A surviving Boolean valuation can be impossible for arithmetic.
        // Do not publish it as a sample in either the CLI or the editor.
        Some(_) if problem.terms.iter().any(|(sort, _, _)| *sort == "Int") => {
            Err(Failure::Message(
                "The goal remains open. `close` does not infer integer bounds or calculate sums and products. If the proof needs integer arithmetic, supply it with `arith` lines before `close`.",
            ))
        }
        Some(_) if problem.terms.iter().any(|(sort, _, _)| *sort == "Real") => {
            Err(Failure::Message(
                "The goal remains open. `close` treats Real arithmetic as opaque. Supply the required `arith` steps before `close`.",
            ))
        }
        Some(_)
            if problem
                .terms
                .iter()
                .any(|(sort, _, _)| crate::syntax::word::width(sort).is_some()) =>
        {
            Err(Failure::Message(
                "The goal remains open. `close` treats word operations as opaque. Use `arith` with `by word` for literal calculations or to undo an addition.",
            ))
        }
        Some(assignment) => Err(Failure::Assignment(
            problem.surviving_assignment(&assignment),
        )),
    }
}

impl<'a> Problem<'a> {
    fn new() -> Self {
        let terms = vec![
            (BOOL, Node::Value(false), None),
            (BOOL, Node::Value(true), None),
        ];
        Self {
            ids: terms
                .iter()
                .enumerate()
                .map(|(id, (sort, node, _))| ((*sort, node.clone()), id))
                .collect(),
            terms,
            clauses: vec![vec![Lit(FALSE, false)], vec![Lit(TRUE, true)]],
            partial_datatypes: false,
        }
    }

    fn lower(
        &mut self,
        carriers: &mut Carriers<'_>,
        term: &'a Term,
        depth: usize,
        budget: &mut Budget,
    ) -> Checked<Id> {
        budget.spend(1)?;
        if depth >= EXPRESSION_DEPTH {
            return Err(LIMIT);
        }
        let node = match term.kind() {
            Kind::False => Node::Value(false),
            Kind::Local(name) => Node::Local(name),
            Kind::App(name, args) => {
                if args.len() > MAX_TERMS {
                    return Err(LIMIT);
                }
                let arguments = args
                    .iter()
                    .map(|arg| self.lower(carriers, arg, depth + 1, budget))
                    .collect::<Checked<_>>()?;
                self.application(carriers, name, term.sort(), arguments, budget)?
            }
            Kind::Eq(a, b) | Kind::Or(a, b) | Kind::Imp(a, b) => {
                let a = self.lower(carriers, a, depth + 1, budget)?;
                let b = self.lower(carriers, b, depth + 1, budget)?;
                match term.kind() {
                    Kind::Eq(..) => Node::Eq(a, b),
                    Kind::Or(..) => Node::Or(a, b),
                    _ => Node::Imp(a, b),
                }
            }
            Kind::Forall(..) | Kind::Bound(_) => {
                return Err("ground check found an unsupported quantified or bound term");
            }
        };
        self.intern(term.sort(), node, Some(term))
    }

    fn application(
        &self,
        carriers: &mut Carriers<'_>,
        name: &'a str,
        sort: &str,
        arguments: Vec<Id>,
        budget: &mut Budget,
    ) -> Checked<Node<'a>> {
        if let Some(result) = name.strip_prefix("$ite.") {
            let [guard, yes, no] = arguments[..] else {
                return Err("malformed internal conditional");
            };
            if result != sort
                || self.terms[guard].0 != BOOL
                || self.terms[yes].0 != sort
                || self.terms[no].0 != sort
            {
                return Err("ill-sorted internal conditional");
            }
            return Ok(Node::Ite(guard, yes, no));
        }
        let is_constructor = carriers.is_constructor(sort, name, budget)?;
        Ok(Node::App(name, arguments, is_constructor))
    }

    fn intern(&mut self, sort: &'a str, node: Node<'a>, source: Option<&'a Term>) -> Checked<Id> {
        if let Some(&id) = self.ids.get(&(sort, node.clone())) {
            return Ok(id);
        }
        let id = self.terms.len();
        if id == MAX_TERMS {
            return Err(LIMIT);
        }
        // GR-BOOL. Name the gate output by id and assert both directions
        // of its truth condition. Equalities are checked by the theory pass.
        if let Node::Or(a, b) | Node::Imp(a, b) = node {
            let a = Lit(a, matches!(node, Node::Or(..)));
            let b = Lit(b, true);
            self.clauses.push(vec![Lit(id, false), a, b]);
            self.clauses.push(vec![Lit(id, true), Lit(a.0, !a.1)]);
            self.clauses.push(vec![Lit(id, true), Lit(b.0, !b.1)]);
        }
        self.ids.insert((sort, node.clone()), id);
        self.terms.push((sort, node.clone(), source));
        if let Node::Ite(guard, yes, no) = node {
            // GR-ITE. Each value equation is required only on its selected branch.
            for (branch, sign) in [(yes, true), (no, false)] {
                let eq = self.intern(BOOL, Node::Eq(id, branch), None)?;
                self.clauses.push(vec![Lit(guard, !sign), Lit(eq, true)]);
            }
        }
        Ok(id)
    }

    fn surviving_assignment(&self, assignment: &[Option<bool>]) -> GroundAssignment {
        const DISPLAYED_VALUES: usize = 12;
        let mut values = self
            .terms
            .iter()
            .zip(assignment)
            .filter_map(|((_, node, term), sign)| {
                if matches!(node, Node::Eq(..) | Node::App(..) | Node::Local(..)) {
                    Some(((*term)?, (*sign)?))
                } else {
                    None
                }
            });
        GroundAssignment {
            values: values
                .by_ref()
                .take(DISPLAYED_VALUES)
                .map(|(term, value)| GroundValue {
                    term: term.to_string(),
                    value,
                })
                .collect(),
            partial_datatypes: self.partial_datatypes,
            truncated: values.next().is_some(),
        }
    }
}

fn assignment_message(assignment: &GroundAssignment) -> String {
    let mut explanation = String::from(if assignment.partial_datatypes {
        "With partial datatype reasoning, a Boolean assignment survives with the goal false."
    } else {
        "The ground facts still allow the goal to be false."
    });
    let mut choices = assignment
        .values
        .iter()
        .map(|GroundValue { term, value }| format!("{term} is {value}"))
        .collect::<Vec<_>>();
    if assignment.truncated {
        choices.push("…".into());
    }
    if !choices.is_empty() {
        explanation.push_str(" Ground assignments include ");
        explanation.push_str(&choices.join(", "));
        explanation.push('.');
    }
    explanation.push_str(" The source goal remains open. Unexpanded calls are treated as opaque.");
    explanation
}
