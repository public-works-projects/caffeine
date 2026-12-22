//! R-TERM-05 Design A. Try finite typed arguments and leave descent to replay.
use caffeine_kernel::{
    Obligation,
    syntax::{Expr, Param},
};
use std::collections::BTreeMap;

use super::super::arithmetic::source::{rendered, sort};
use super::{ARITY, TRIALS};

const VISITS: usize = 256;
const DEPTH: usize = 16;
const ROOTS: usize = 64;
const TERM_NODES: usize = 24;
const TERM_BYTES: usize = 128;
const CHOICES: usize = 12;

type Observed<'a> = BTreeMap<&'a str, Vec<String>>;
type Local<'a> = (&'a str, &'a str);

pub(super) fn offsets(
    goal: &Obligation,
    params: &[Param],
    formal: &[Param],
    limit: usize,
) -> Vec<Vec<String>> {
    if formal.is_empty() || formal.len() > ARITY || limit == 0 {
        return Vec::new();
    }
    let mut out = Candidates {
        tuples: Vec::new(),
        limit: limit.min(TRIALS + 1),
    };
    let observed = observations(goal, formal);
    let locals = local_terms(goal, formal);
    let anchored: Vec<_> = formal
        .iter()
        .enumerate()
        .map(|(i, param)| {
            let name = &params.get(i)?.name;
            (goal.locals.get(name) == Some(&param.sort) && source_name(goal, name))
                .then_some(name.as_str())
        })
        .collect();
    let Some(base) = base_tuple(&anchored, formal, &locals, &observed) else {
        return out.tuples;
    };
    for (index, name) in anchored.iter().enumerate() {
        if formal[index].sort == "Int"
            && let Some(name) = name
        {
            out.nudge(&base, index, name);
        }
    }
    if anchored.iter().any(Option::is_none) {
        out.push(base.clone());
    }
    variants(&mut out, &base, formal, &locals, &observed);
    out.tuples
}

fn source_name(goal: &Obligation, name: &str) -> bool {
    name.len() <= TERM_BYTES
        && !crate::parser::reserved(name)
        && rendered(goal, &Expr::Name(name.to_owned())).is_some()
}

fn local_terms<'a>(goal: &'a Obligation, formal: &[Param]) -> Vec<Local<'a>> {
    goal.locals
        .iter()
        .take(ROOTS)
        .filter(|(name, sort)| {
            formal.iter().any(|param| &param.sort == *sort) && source_name(goal, name)
        })
        .map(|(name, sort)| (name.as_str(), sort.as_str()))
        .collect()
}

fn base_tuple(
    anchored: &[Option<&str>],
    formal: &[Param],
    locals: &[Local<'_>],
    observed: &Observed<'_>,
) -> Option<Vec<String>> {
    formal
        .iter()
        .zip(anchored)
        .map(|(param, name)| {
            name.or_else(|| {
                locals
                    .iter()
                    .find(|(_, sort)| *sort == param.sort)
                    .map(|(name, _)| *name)
            })
            .or_else(|| observed[param.sort.as_str()].first().map(String::as_str))
            .map(str::to_owned)
        })
        .collect()
}

struct Candidates {
    tuples: Vec<Vec<String>>,
    limit: usize,
}

impl Candidates {
    fn full(&self) -> bool {
        self.tuples.len() >= self.limit
    }

    fn push(&mut self, candidate: Vec<String>) {
        if !self.full() && !self.tuples.contains(&candidate) {
            self.tuples.push(candidate);
        }
    }

    fn replace(&mut self, base: &[String], index: usize, value: &str) {
        if !self.full() && base[index] != value {
            let mut result = base.to_vec();
            result[index] = value.to_owned();
            self.push(result);
        }
    }

    fn nudge(&mut self, base: &[String], index: usize, value: &str) {
        if value
            .trim_start_matches('-')
            .bytes()
            .all(|b| b.is_ascii_digit())
        {
            return;
        }
        for op in ["-", "+"] {
            self.replace(base, index, &format!("{value} {op} 1"));
        }
    }
}

// Interleave changes across positions with same-sort transpositions. Longer
// offset expressions come after the written terms and their subterms.
fn variants(
    out: &mut Candidates,
    base: &[String],
    formal: &[Param],
    locals: &[Local<'_>],
    observed: &Observed<'_>,
) {
    let mut swaps = (0..formal.len())
        .flat_map(|i| (i + 1..formal.len()).map(move |j| (i, j)))
        .filter(|&(i, j)| formal[i].sort == formal[j].sort && base[i] != base[j]);
    let choices: Vec<Vec<_>> = formal
        .iter()
        .map(|param| {
            observed[param.sort.as_str()]
                .iter()
                .map(String::as_str)
                .chain(
                    locals
                        .iter()
                        .filter(|(_, sort)| *sort == param.sort)
                        .map(|(name, _)| *name),
                )
                .take(CHOICES)
                .collect()
        })
        .collect();
    for round in 0..CHOICES {
        if out.full() {
            return;
        }
        if let Some((i, j)) = swaps.next() {
            let mut swapped = base.to_vec();
            swapped.swap(i, j);
            out.push(swapped);
        }
        for (index, terms) in choices.iter().enumerate() {
            if let Some(term) = terms.get(round) {
                out.replace(base, index, term);
            }
        }
    }
    for (index, terms) in choices.iter().enumerate() {
        if formal[index].sort == "Int" {
            for term in terms {
                if out.full() {
                    return;
                }
                out.nudge(base, index, term);
            }
        }
    }
}

fn observations<'a>(goal: &Obligation, formal: &'a [Param]) -> Observed<'a> {
    let mut terms: Observed<'a> = formal
        .iter()
        .map(|param| (param.sort.as_str(), Vec::new()))
        .collect();
    let mut remaining = VISITS;
    let visible = std::iter::once(&goal.goal)
        .chain(goal.hypotheses.values().take(ROOTS))
        .chain(
            goal.instances
                .iter()
                .take(ROOTS)
                .flat_map(|(_, _, facts)| facts)
                .take(ROOTS),
        );
    for expr in visible {
        if remaining == 0 {
            break;
        }
        visit(goal, expr, DEPTH, &mut remaining, &mut terms);
    }
    terms
}

fn visit(
    goal: &Obligation,
    expr: &Expr,
    depth: usize,
    visits: &mut usize,
    terms: &mut Observed<'_>,
) {
    if *visits == 0 {
        return;
    }
    *visits -= 1;
    let mut term_nodes = TERM_NODES;
    if small_term(expr, &mut term_nodes)
        && let Some(sort) = sort(goal, expr)
        && let Some(bucket) = terms.get_mut(sort.as_str())
        && bucket.len() < CHOICES
        && let Some(text) = rendered(goal, expr)
        && text.len() <= TERM_BYTES
        && !bucket.contains(&text)
    {
        bucket.push(text);
    }
    if depth <= 1 {
        return;
    }
    match expr {
        Expr::App(_, args) => {
            for arg in args {
                if *visits == 0 {
                    break;
                }
                visit(goal, arg, depth - 1, visits, terms);
            }
        }
        Expr::Imp(a, b) | Expr::Or(a, b) | Expr::Eq(a, b) => {
            visit(goal, a, depth - 1, visits, terms);
            visit(goal, b, depth - 1, visits, terms);
        }
        _ => {}
    }
}

// Bound the work before asking the renderer to inspect a candidate subtree.
fn small_term(expr: &Expr, nodes: &mut usize) -> bool {
    let Some(next) = nodes.checked_sub(1) else {
        return false;
    };
    *nodes = next;
    match expr {
        Expr::Name(name) => name.len() <= TERM_BYTES && !crate::parser::reserved(name),
        Expr::App(name, args) => {
            name.len() <= TERM_BYTES
                && !crate::parser::reserved(name)
                && args.len() <= ARITY
                && args.iter().all(|arg| small_term(arg, nodes))
        }
        Expr::Eq(a, b) => small_term(a, nodes) && small_term(b, nodes),
        Expr::False => true,
        _ => false,
    }
}

#[cfg(test)]
mod tests;
