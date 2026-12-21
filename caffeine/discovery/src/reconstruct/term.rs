//! Term collection, substitution, and matching for untrusted search.
use super::render::render_term;
use super::{Scope, Signatures, Substitution};
use caffeine_kernel::syntax::Expr;
use std::collections::{BTreeMap, BTreeSet};

const TERMS_PER_SORT: usize = 48;

pub(super) fn candidates(
    scope: &Scope,
    goal: &Expr,
    signatures: &Signatures,
) -> BTreeMap<String, Vec<Expr>> {
    let mut candidates = Candidates {
        locals: &scope.locals,
        signatures,
        terms: BTreeMap::new(),
    };
    candidates.add_subterms(goal, &mut vec![]);
    for name in scope.locals.keys() {
        candidates.add(&Expr::Name(name.clone()), &[]);
    }
    for fact in &scope.facts {
        candidates.add_subterms(&fact.formula, &mut vec![]);
    }
    for (name, (args, _)) in signatures {
        if args.is_empty() {
            candidates.add(&Expr::Name(name.clone()), &[]);
        }
    }
    candidates.terms
}

pub(super) fn term_sort<'a>(
    term: &Expr,
    locals: &'a BTreeMap<String, String>,
    signatures: &'a Signatures,
) -> Option<&'a str> {
    fn application_sort<'a>(
        name: &str,
        args: &[Expr],
        locals: &'a BTreeMap<String, String>,
        signatures: &'a Signatures,
    ) -> Option<&'a str> {
        let (inputs, output) = signatures.get(name)?;
        (inputs.len() == args.len()
            && inputs.iter().zip(args).all(|(expected, arg)| {
                term_sort(arg, locals, signatures) == Some(expected.as_str())
            }))
        .then_some(output.as_str())
    }
    match term {
        Expr::Name(name) => locals
            .get(name)
            .map(String::as_str)
            .or_else(|| application_sort(name, &[], locals, signatures)),
        Expr::App(name, args) => application_sort(name, args, locals, signatures),
        _ => None,
    }
}

struct Candidates<'a> {
    locals: &'a BTreeMap<String, String>,
    signatures: &'a Signatures,
    terms: BTreeMap<String, Vec<Expr>>,
}

impl Candidates<'_> {
    fn add(&mut self, term: &Expr, bound: &[&str]) {
        if let Some(sort) = term_sort(term, self.locals, self.signatures) {
            let pool = self.terms.entry(sort.to_owned()).or_default();
            if pool.len() < TERMS_PER_SORT
                && !captures(term, bound)
                && !pool.iter().any(|seen| same_formula(seen, term))
            {
                pool.push(term.clone());
            }
        }
    }

    fn add_subterms<'a>(&mut self, term: &'a Expr, bound: &mut Vec<&'a str>) {
        match term {
            Expr::Name(..) => self.add(term, bound),
            Expr::App(_, args) => {
                self.add(term, bound);
                for arg in args {
                    self.add_subterms(arg, bound);
                }
            }
            Expr::Eq(a, b) | Expr::Imp(a, b) | Expr::Or(a, b) => {
                self.add_subterms(a, bound);
                self.add_subterms(b, bound);
            }
            Expr::Forall(param, body) => {
                bound.push(&param.name);
                self.add_subterms(body, bound);
                bound.pop();
            }
            Expr::False => {}
        }
    }
}

pub(super) fn reserve_binders(formula: &Expr, names: &mut BTreeSet<String>) {
    match formula {
        Expr::Forall(param, body) => {
            names.insert(param.name.clone());
            reserve_binders(body, names);
        }
        Expr::App(_, args) => {
            for arg in args {
                reserve_binders(arg, names);
            }
        }
        Expr::Eq(a, b) | Expr::Imp(a, b) | Expr::Or(a, b) => {
            reserve_binders(a, names);
            reserve_binders(b, names);
        }
        _ => {}
    }
}

fn captures(term: &Expr, bound: &[&str]) -> bool {
    match term {
        Expr::Name(name) => bound.contains(&name.as_str()),
        Expr::App(_, xs) => xs.iter().any(|x| captures(x, bound)),
        _ => false,
    }
}

pub(super) fn substitute(expr: &Expr, bindings: &Substitution) -> Expr {
    // Substitution values are sort-checked first-order terms from the
    // current scope. Exported binder names and generated locals are disjoint.
    match expr {
        Expr::Name(s) => bindings.get(s).unwrap_or(expr).clone(),
        Expr::App(f, args) => Expr::App(
            f.clone(),
            args.iter().map(|a| substitute(a, bindings)).collect(),
        ),
        Expr::Eq(a, b) => Expr::Eq(
            Box::new(substitute(a, bindings)),
            Box::new(substitute(b, bindings)),
        ),
        Expr::Imp(a, b) => Expr::Imp(
            Box::new(substitute(a, bindings)),
            Box::new(substitute(b, bindings)),
        ),
        Expr::Or(a, b) => Expr::Or(
            Box::new(substitute(a, bindings)),
            Box::new(substitute(b, bindings)),
        ),
        Expr::Forall(p, body) if bindings.contains_key(&p.name) => {
            let mut inner = bindings.clone();
            inner.remove(&p.name);
            Expr::Forall(p.clone(), Box::new(substitute(body, &inner)))
        }
        Expr::Forall(p, body) => Expr::Forall(p.clone(), Box::new(substitute(body, bindings))),
        Expr::False => Expr::False,
    }
}

pub(super) fn match_conclusion(
    pattern: &Expr,
    target: &Expr,
    scope: &Scope,
    signatures: &Signatures,
    variables: &BTreeMap<&str, &str>,
) -> Option<Substitution> {
    let mut assign = Substitution::new();
    match_expr(pattern, target, &mut vec![], &mut |name, term, bound| {
        let expected = variables.get(name)?;
        if term_sort(term, &scope.locals, signatures) != Some(*expected)
            || render_term(term).is_none()
            || captures(term, &bound.iter().map(|pair| pair.1).collect::<Vec<_>>())
        {
            return Some(false);
        }
        if let Some(old) = assign.get(name) {
            Some(same_formula(old, term))
        } else {
            assign.insert(name.to_owned(), term.clone());
            Some(true)
        }
    })
    .then_some(assign)
}

pub(super) fn same_formula(a: &Expr, b: &Expr) -> bool {
    match_expr(a, b, &mut vec![], &mut |_, _, _| None)
}

fn match_expr<'a>(
    pattern: &'a Expr,
    target: &'a Expr,
    bound: &mut Vec<(&'a str, &'a str)>,
    variable: &mut impl FnMut(&str, &Expr, &[(&str, &str)]) -> Option<bool>,
) -> bool {
    match (pattern, target) {
        (Expr::Name(name), _) => match_name(name, target, bound, variable),
        (Expr::App(f, xs), Expr::App(g, ys)) => {
            f == g
                && xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(ys)
                    .all(|(x, y)| match_expr(x, y, bound, variable))
        }
        (Expr::App(f, xs), Expr::Name(g)) => {
            f == g && xs.is_empty() && !bound.iter().any(|(_, right)| right == g)
        }
        (Expr::Eq(a, b), Expr::Eq(c, d))
        | (Expr::Imp(a, b), Expr::Imp(c, d))
        | (Expr::Or(a, b), Expr::Or(c, d)) => {
            match_expr(a, c, bound, variable) && match_expr(b, d, bound, variable)
        }
        (Expr::Forall(p, a), Expr::Forall(q, b)) if p.sort == q.sort => {
            bound.push((&p.name, &q.name));
            let result = match_expr(a, b, bound, variable);
            bound.pop();
            result
        }
        (Expr::False, Expr::False) => true,
        _ => false,
    }
}

fn match_name(
    name: &str,
    target: &Expr,
    bound: &[(&str, &str)],
    variable: &mut impl FnMut(&str, &Expr, &[(&str, &str)]) -> Option<bool>,
) -> bool {
    let index = bound.iter().rposition(|(left, _)| *left == name);
    if let Some(index) = index {
        return matches!(target, Expr::Name(other)
            if bound.iter().rposition(|(_, right)| right == other) == Some(index));
    }
    if let Some(result) = variable(name, target, bound) {
        return result;
    }
    match target {
        Expr::Name(other) => name == other && !bound.iter().any(|(_, right)| right == other),
        Expr::App(other, args) => name == other && args.is_empty(),
        _ => false,
    }
}
