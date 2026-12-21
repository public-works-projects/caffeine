//! Eliminate quantified and implicational premises in source order.
use super::render::{render_application, render_term};
use super::term::{match_conclusion, same_formula, substitute, term_sort};
use super::{Fact, PROOF_DEPTH, Scope, Search, Signatures, Substitution};
use caffeine_kernel::syntax::{Expr, Param};
use std::collections::BTreeMap;

pub(super) enum Step<'a> {
    Specialize(&'a Param),
    Apply(&'a Expr),
}

#[derive(Default)]
struct Spine<'a> {
    steps: Vec<Step<'a>>,
    variables: BTreeMap<&'a str, &'a str>,
}

impl<'a> Spine<'a> {
    fn extend(&mut self, head: &'a Expr) -> Option<&'a Expr> {
        match head {
            Expr::Forall(param, body) => {
                if self.variables.insert(&param.name, &param.sort).is_some() {
                    return None;
                }
                self.steps.push(Step::Specialize(param));
                Some(body)
            }
            Expr::Imp(premise, conclusion) => {
                self.steps.push(Step::Apply(premise));
                Some(conclusion)
            }
            _ => None,
        }
    }
}

struct Application<'a> {
    scope: &'a Scope,
    candidates: &'a BTreeMap<String, Vec<Expr>>,
    depth: usize,
}

impl Search<'_> {
    pub(super) fn use_fact(
        &mut self,
        scope: &Scope,
        fact: &Fact,
        goal: &Expr,
        candidates: &BTreeMap<String, Vec<Expr>>,
        depth: usize,
    ) -> Option<String> {
        let context = Application {
            scope,
            candidates,
            depth,
        };
        let mut head = &fact.formula;
        let mut spine = Spine::default();
        loop {
            if !self.charge() || spine.steps.len() >= PROOF_DEPTH {
                return None;
            }
            if !spine.steps.is_empty()
                && let Some(bindings) =
                    match_conclusion(head, goal, scope, self.signatures, &spine.variables)
                && let Some(args) =
                    self.complete_spine(&context, &fact.name, &spine.steps, bindings)
            {
                return Some(render_application(&fact.name, &spine.steps, &args));
            }
            head = spine.extend(head)?;
        }
    }

    fn complete_spine(
        &mut self,
        context: &Application<'_>,
        name: &str,
        steps: &[Step<'_>],
        bindings: Substitution,
    ) -> Option<Vec<String>> {
        let params: Vec<_> = steps
            .iter()
            .filter_map(|step| match step {
                Step::Specialize(param) => Some(*param),
                Step::Apply(_) => None,
            })
            .collect();
        let mut arguments = vec![];
        // Preserve the combination from each reported instantiation.
        // Mixing hints from separate matches is ordinary fallback search.
        for (_, terms) in self.hints.iter().filter(|(label, _)| label == name) {
            if let Some(guided) =
                merge_hint(&bindings, &params, terms, context.scope, self.signatures)
                && let Some(args) = self.apply_steps(context, steps, guided, &mut arguments)
            {
                return Some(args);
            }
        }
        self.apply_steps(context, steps, bindings, &mut arguments)
    }

    fn apply_steps(
        &mut self,
        context: &Application<'_>,
        steps: &[Step<'_>],
        bindings: Substitution,
        arguments: &mut Vec<String>,
    ) -> Option<Vec<String>> {
        if !self.charge() {
            return None;
        }
        let Some((step, rest)) = steps.split_first() else {
            return Some(arguments.clone());
        };
        match step {
            Step::Apply(premise) => {
                let goal = substitute(premise, &bindings);
                let proof = self.prove(context.scope, &goal, context.depth)?;
                arguments.push(proof);
                let result = self.apply_steps(context, rest, bindings, arguments);
                arguments.pop();
                result
            }
            Step::Specialize(param) => self.specialize(context, rest, bindings, arguments, param),
        }
    }

    fn specialize(
        &mut self,
        context: &Application<'_>,
        rest: &[Step<'_>],
        mut bindings: Substitution,
        arguments: &mut Vec<String>,
        param: &Param,
    ) -> Option<Vec<String>> {
        if let Some(term) = bindings.get(&param.name) {
            arguments.push(render_term(term)?);
            let result = self.apply_steps(context, rest, bindings, arguments);
            arguments.pop();
            return result;
        }
        for term in context.candidates.get(&param.sort).into_iter().flatten() {
            bindings.insert(param.name.clone(), term.clone());
            arguments.push(render_term(term)?);
            let result = self.apply_steps(context, rest, bindings.clone(), arguments);
            arguments.pop();
            if result.is_some() || self.remaining == 0 {
                return result;
            }
        }
        None
    }
}

fn merge_hint(
    bindings: &Substitution,
    params: &[&Param],
    terms: &[Expr],
    scope: &Scope,
    signatures: &Signatures,
) -> Option<Substitution> {
    if terms.is_empty() || terms.len() > params.len() {
        return None;
    }
    let mut guided = bindings.clone();
    for (param, term) in params.iter().zip(terms) {
        if term_sort(term, &scope.locals, signatures) != Some(param.sort.as_str())
            || render_term(term).is_none()
        {
            return None;
        }
        if let Some(old) = guided.get(&param.name) {
            if !same_formula(old, term) {
                return None;
            }
        } else {
            guided.insert(param.name.clone(), term.clone());
        }
    }
    Some(guided)
}
