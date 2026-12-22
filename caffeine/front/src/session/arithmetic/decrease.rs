//! Positive source rows for the local close of a tentative numeric decrease.
use super::{
    Names, linear_line, search,
    source::{SourceRow, ambient_rows, as_row, rendered},
};
use caffeine_kernel::{Obligation, syntax::Expr};
use std::collections::BTreeSet;

const MAX_LEAVES: usize = 16;
const SCAN: usize = 128;
const CONTEXT_NODES: usize = 4096;
const ATOM_NODES: usize = 512;
const DEPTH: usize = 24;

pub(in crate::session) fn decrease(
    goal: &Obligation,
    reserved: &mut BTreeSet<String>,
) -> Vec<String> {
    let Some(leaves) = leaves(&goal.goal) else {
        return Vec::new();
    };
    let mut source = None;
    let mut seen = BTreeSet::new();
    let mut names = Names { goal, next: 0 };
    let mut working = Vec::new();
    for atom in leaves {
        let mut nodes = ATOM_NODES;
        if !positive(atom) || !fits(atom, DEPTH, &mut nodes) || visible(goal, atom) {
            continue;
        }
        let Some(text) = rendered(goal, atom) else {
            continue;
        };
        if !seen.insert(text.clone()) {
            continue;
        }
        let Some(row) = as_row(goal, atom) else {
            continue;
        };
        if row.proved_by_norm() {
            let label = fresh(&mut names, reserved);
            working.push(format!("arith {label}: {text} by norm"));
        } else if !row.equality {
            let source = source.get_or_insert_with(|| earlier_rows(goal));
            if let Some(weights) = search::prove_bound(source, row) {
                working.push(linear_line(&fresh(&mut names, reserved), &text, &weights));
            }
        }
    }
    working
}

fn fresh(names: &mut Names<'_>, reserved: &mut BTreeSet<String>) -> String {
    loop {
        let name = names.fresh();
        if reserved.insert(name.clone()) {
            return name;
        }
    }
}

fn earlier_rows(goal: &Obligation) -> Vec<SourceRow> {
    let mut nodes = CONTEXT_NODES;
    ambient_rows(goal, SCAN, |fact| {
        referenceable_row(fact) && fits(fact, DEPTH, &mut nodes)
    })
}

fn positive(expr: &Expr) -> bool {
    matches!(expr, Expr::Eq(..)) || order(expr)
}

fn order(expr: &Expr) -> bool {
    matches!(expr, Expr::App(name, args) if args.len() == 2 &&
        matches!(name.as_str(), "$int.lt" | "$int.le" | "$int.gt" | "$int.ge"))
}

fn referenceable_row(expr: &Expr) -> bool {
    positive(expr) || negated(expr).is_some_and(order)
}

fn visible(goal: &Obligation, atom: &Expr) -> bool {
    goal.hypotheses
        .values()
        .chain(goal.instances.iter().flat_map(|(_, _, facts)| facts))
        .any(|fact| fact == atom)
}

fn fits(expr: &Expr, depth: usize, nodes: &mut usize) -> bool {
    let (Some(depth), Some(left)) = (depth.checked_sub(1), nodes.checked_sub(1)) else {
        return false;
    };
    *nodes = left;
    match expr {
        Expr::App(_, args) if args.len() <= 8 => args.iter().all(|expr| fits(expr, depth, nodes)),
        Expr::Eq(a, b) | Expr::Or(a, b) | Expr::Imp(a, b) => {
            fits(a, depth, nodes) && fits(b, depth, nodes)
        }
        Expr::Name(_) | Expr::False => true,
        _ => false,
    }
}

fn leaves(goal: &Expr) -> Option<Vec<&Expr>> {
    let mut pending = vec![goal];
    let mut leaves = Vec::new();
    while let Some(expr) = pending.pop() {
        if let Some((left, right)) = decomposition(expr) {
            pending.extend([right, left]);
        } else {
            leaves.push(expr);
        }
        if pending.len() + leaves.len() > MAX_LEAVES {
            return None;
        }
    }
    Some(leaves)
}

fn decomposition(expr: &Expr) -> Option<(&Expr, &Expr)> {
    if let Expr::Or(left, right) = expr {
        return Some((left, right));
    }
    // Conjunction is encoded as not (not A or not B).
    let Expr::Or(left, right) = negated(expr)? else {
        return None;
    };
    Some((negated(left)?, negated(right)?))
}

fn negated(expr: &Expr) -> Option<&Expr> {
    let Expr::Imp(body, end) = expr else {
        return None;
    };
    (**end == Expr::False).then_some(body)
}
