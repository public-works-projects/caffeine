//! Bounded proof search over normalized kernel obligations.
//!
//! Solver bindings influence search order. Every proposed deduction is source
//! text and still has to pass parsing and independent replay.
mod application;
mod render;
mod term;

#[cfg(test)]
mod tests;

use caffeine_kernel::Obligation;
use caffeine_kernel::syntax::Expr;
use render::{append_group, render_term};
use std::collections::{BTreeMap, BTreeSet};
use term::{candidates, reserve_binders, same_formula, substitute, term_sort};

const STEP_LIMIT: usize = 24_000;
const PROOF_DEPTH: usize = 24;
const HINT_LIMIT: usize = 128;

type Signatures = BTreeMap<String, (Vec<String>, String)>;
type Substitution = BTreeMap<String, Expr>;

pub fn reconstruct(goal: &Obligation, bindings: &[(String, Vec<Expr>)]) -> Result<String, String> {
    let hints = &bindings[..bindings.len().min(HINT_LIMIT)];
    let scope = Scope {
        id: 0,
        locals: goal.locals.clone(),
        facts: ranked_facts(goal, hints),
    };
    let mut search = Search {
        signatures: &goal.signatures,
        hints,
        reserved: reserved_names(goal),
        serial: 0,
        remaining: STEP_LIMIT,
        active: vec![],
    };
    search
        .prove(&scope, &goal.goal, PROOF_DEPTH)
        .ok_or_else(|| {
            if search.remaining == 0 {
                "proof reconstruction exhausted its search budget".into()
            } else {
                "no proof found by bounded reconstruction from the in-scope premises".into()
            }
        })
}

fn reserved_names(goal: &Obligation) -> BTreeSet<String> {
    let mut reserved = goal.reserved.clone();
    reserved.extend(goal.locals.keys().cloned());
    reserved.extend(goal.signatures.keys().cloned());
    reserved.extend(goal.globals.keys().cloned());
    reserved.extend(goal.hypotheses.keys().cloned());
    for formula in goal
        .globals
        .values()
        .chain(goal.hypotheses.values())
        .chain([&goal.goal])
    {
        reserve_binders(formula, &mut reserved);
    }
    reserved
}

fn ranked_facts(goal: &Obligation, hints: &[(String, Vec<Expr>)]) -> Vec<Fact> {
    let mut facts = goal
        .hypotheses
        .iter()
        .chain(&goal.globals)
        .map(|(name, formula)| Fact {
            name: name.clone(),
            formula: formula.clone(),
        })
        .collect::<Vec<_>>();
    let hinted_names: BTreeSet<_> = hints
        .iter()
        .filter_map(|(name, terms)| {
            (!terms.is_empty()
                && terms.iter().all(|term| {
                    term_sort(term, &goal.locals, &goal.signatures).is_some()
                        && render_term(term).is_some()
                }))
            .then_some(name.as_str())
        })
        .collect();
    facts.sort_by_key(|fact| !hinted_names.contains(fact.name.as_str()));
    facts
}

#[derive(Clone)]
struct Fact {
    name: String,
    formula: Expr,
}

#[derive(Clone)]
struct Scope {
    id: usize,
    locals: BTreeMap<String, String>,
    facts: Vec<Fact>,
}

struct Search<'a> {
    signatures: &'a Signatures,
    hints: &'a [(String, Vec<Expr>)],
    reserved: BTreeSet<String>,
    serial: usize,
    remaining: usize,
    active: Vec<(usize, Expr)>,
}

impl Search<'_> {
    fn charge(&mut self) -> bool {
        if self.remaining == 0 {
            return false;
        }
        self.remaining -= 1;
        true
    }

    fn fresh(&mut self, scope: &Scope, stem: &str) -> String {
        self.serial += 1;
        // Names can be reused across sibling proof arguments. Each extended
        // scope still gets a distinct identity for cycle detection.
        for suffix in 0.. {
            let name = if suffix == 0 {
                stem.to_owned()
            } else {
                format!("{stem}{suffix}")
            };
            if !self.reserved.contains(&name)
                && !scope.locals.contains_key(&name)
                && !scope.facts.iter().any(|fact| fact.name == name)
            {
                return name;
            }
        }
        unreachable!("a finite scope cannot use every suffix")
    }

    fn prove(&mut self, scope: &Scope, goal: &Expr, depth: usize) -> Option<String> {
        if depth == 0
            || !self.charge()
            || self
                .active
                .iter()
                .any(|(id, current)| *id == scope.id && same_formula(current, goal))
        {
            return None;
        }
        self.active.push((scope.id, goal.clone()));
        let result = self.try_rules(scope, goal, depth - 1);
        self.active.pop();
        result
    }

    fn try_rules(&mut self, scope: &Scope, goal: &Expr, depth: usize) -> Option<String> {
        for fact in &scope.facts {
            if !self.charge() {
                return None;
            }
            if same_formula(&fact.formula, goal) {
                return Some(fact.name.clone());
            }
        }
        if let Some(proof) = self.prove_by_form(scope, goal, depth) {
            return Some(proof);
        }
        let candidates = candidates(scope, goal, self.signatures);
        for fact in &scope.facts {
            if let Some(proof) = self.use_fact(scope, fact, goal, &candidates, depth) {
                return Some(proof);
            }
            if self.remaining == 0 {
                break;
            }
        }
        None
    }

    fn prove_by_form(&mut self, scope: &Scope, goal: &Expr, depth: usize) -> Option<String> {
        match goal {
            Expr::Eq(lhs, rhs) => {
                if same_formula(lhs, rhs) {
                    return Some("refl".into());
                }
                if let (Expr::App(symbol, args), Expr::App(other, other_args)) =
                    (lhs.as_ref(), rhs.as_ref())
                    && symbol == other
                    && args.len() == other_args.len()
                    && let Some(proof) = self.congruence(scope, symbol, args, other_args, depth)
                {
                    return Some(proof);
                }
            }
            Expr::Forall(..) | Expr::Imp(..) => {
                if let Some(proof) = self.introduce(scope, goal, depth) {
                    return Some(proof);
                }
            }
            Expr::Or(left, right) => {
                for (name, part) in [("orLeft", left), ("orRight", right)] {
                    if let Some(proof) = self.prove(scope, part, depth) {
                        let mut result = name.to_owned();
                        append_group(&mut result, &[proof]);
                        return Some(result);
                    }
                }
            }
            _ => {}
        }
        None
    }

    fn introduce(&mut self, scope: &Scope, goal: &Expr, depth: usize) -> Option<String> {
        let mut inner = scope.clone();
        let mut current = goal.clone();
        let mut binders = vec![];
        while binders.len() < PROOF_DEPTH {
            let next = match &current {
                Expr::Forall(param, body) => {
                    let name = self.fresh(&inner, "x");
                    let next = substitute(
                        body,
                        &BTreeMap::from([(param.name.clone(), Expr::Name(name.clone()))]),
                    );
                    inner.locals.insert(name.clone(), param.sort.clone());
                    binders.push(name);
                    next
                }
                Expr::Imp(premise, conclusion) => {
                    let name = self.fresh(&inner, "hx");
                    inner.facts.insert(
                        0,
                        Fact {
                            name: name.clone(),
                            formula: *premise.clone(),
                        },
                    );
                    binders.push(name);
                    *conclusion.clone()
                }
                _ => break,
            };
            current = next;
            inner.id = self.serial;
        }
        self.prove(&inner, &current, depth)
            .map(|body| format!("fun {} => {body}", binders.join(" ")))
    }

    fn congruence(
        &mut self,
        scope: &Scope,
        symbol: &str,
        left: &[Expr],
        right: &[Expr],
        depth: usize,
    ) -> Option<String> {
        let mut slots = vec![];
        let mut proofs = vec![];
        for (a, b) in left.iter().zip(right) {
            if same_formula(a, b)
                && let Some(term) = render_term(a)
            {
                slots.push(term);
            } else {
                slots.push("_".to_owned());
                proofs.push(self.prove(
                    scope,
                    &Expr::Eq(Box::new(a.clone()), Box::new(b.clone())),
                    depth,
                )?);
            }
        }
        let mut result = format!("congr {symbol}");
        append_group(&mut result, &slots);
        append_group(&mut result, &proofs);
        Some(result)
    }
}
