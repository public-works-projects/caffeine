//! R-ARITH-06/06b. Use division laws as candidate rows, then ask the usual
//! source replay to check the entire edit. Never import a solver evaluation.
use super::{
    Names, Obligation, Proof, Row, SourceRow, as_row, input_rows, linear, linear_line, rendered,
};
use caffeine_kernel::syntax::Expr;

mod candidates;

struct Proposal {
    row: Row,
    text: String,
    working: String,
}

pub(super) fn prove(
    goal: &Obligation,
    sources: &[SourceRow],
    accept: &mut impl FnMut(&[String]) -> bool,
) -> Option<Proof> {
    let proposals = candidates::candidates(goal)
        .into_iter()
        .filter_map(|item| {
            Some(Proposal {
                row: as_row(goal, &item.conclusion)?,
                text: rendered(goal, &item.conclusion)?,
                working: item.working,
            })
        })
        .collect::<Vec<_>>();
    if proposals.is_empty() {
        return None;
    }
    if let Some(lines) = direct(goal, &proposals)
        && accept(&lines)
    {
        return Some(lines);
    }
    let lines = combined(goal, sources, &proposals)?;
    accept(&lines).then_some(lines)
}

fn direct(goal: &Obligation, proposals: &[Proposal]) -> Option<Proof> {
    let mut names = Names { goal, next: 0 };
    let mut lines = Vec::new();
    let mut pending = vec![&goal.goal];
    while let Some(term) = pending.pop() {
        if let Some((a, b)) = conjuncts(term) {
            if lines.len() + pending.len() + 2 > 8 {
                return None;
            }
            pending.extend([b, a]);
            continue;
        }
        let row = as_row(goal, term)?;
        let reverse = row.equality.then(|| row.poly.scale(&(-1).into())).flatten();
        let proposal = proposals
            .iter()
            .find(|p| p.row == row || (p.row.equality && Some(&p.row.poly) == reverse.as_ref()))?;
        let text = rendered(goal, term)?;
        lines.push(format!(
            "arith {}: {text} by {}",
            names.fresh(),
            proposal.working
        ));
    }
    Some(lines)
}

// The source reader represents a and b by not (not a or not b).
fn conjuncts(expr: &Expr) -> Option<(&Expr, &Expr)> {
    fn negated(expr: &Expr) -> Option<&Expr> {
        let Expr::Imp(body, bottom) = expr else {
            return None;
        };
        matches!(**bottom, Expr::False).then_some(body)
    }
    let Expr::Or(a, b) = negated(expr)? else {
        return None;
    };
    Some((negated(a)?, negated(b)?))
}

// Reuse the bounded elimination pass with both directions of equalities.
// Use internal labels for elimination. Number only the surviving steps.
fn combined(goal: &Obligation, sources: &[SourceRow], proposals: &[Proposal]) -> Option<Proof> {
    let mut names = Names { goal, next: 0 };
    let mut input = input_rows(sources);
    let mut extra = Vec::new();
    for (index, p) in proposals.iter().enumerate() {
        if input.len() + 2 > linear::MAX_ROWS {
            break;
        }
        let label = format!("$division.{index}");
        input.push(linear::Combination::input(
            label.clone(),
            p.row.poly.clone(),
            1,
        ));
        if p.row.equality {
            let reverse = p.row.poly.scale(&(-1).into())?;
            input.push(linear::Combination::input(label.clone(), reverse, -1));
        }
        extra.push((label, p));
    }
    let mut weights = linear::contradiction(&input)?.weights;
    let mut lines = Proof::new();
    for (key, proposal) in extra {
        if let Some(weight) = weights.remove(&key) {
            let name = names.fresh();
            lines.push(format!(
                "arith {name}: {} by {}",
                proposal.text, proposal.working
            ));
            weights.insert(name, weight);
        }
    }
    if lines.is_empty() {
        return None;
    }
    lines.push(linear_line(&names.fresh(), "false", &weights));
    Some(lines)
}
