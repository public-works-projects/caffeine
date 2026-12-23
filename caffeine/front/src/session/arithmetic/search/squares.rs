use crate::session::arithmetic::{
    polynomial::Polynomial,
    source::{as_row, polynomial, rendered},
};
use caffeine_kernel::{Obligation, syntax::Expr};
use num_bigint::Sign;

const MAX_SQUARES: usize = 8;
const MAX_ATTEMPTS: usize = 16;
const MAX_VISITS: usize = 48;
const MAX_MIXED: usize = 4;

// R-ARITH-05. [RocqMicromega91] Rocq 9.1 Micromega, nra/nia, motivates
// generating squares before linear search. Our mixed-term factors are guided
// by the goal. The kernel recomputes each proposed square.
pub(super) fn candidates(goal: &Obligation) -> Vec<(Polynomial, String)> {
    let mut squares = Squares::default();
    let target = as_row(goal, &goal.goal).map(|row| row.poly);
    if let Some(target) = &target {
        mixed_terms(target, &mut squares);
    }

    let mut visits = MAX_VISITS;
    repeated_products(goal, &goal.goal, &mut visits, &mut squares);
    if let Some(target) = &target {
        square_monomials(target, &mut squares);
    }
    let uses = goal
        .instances
        .iter()
        .take(MAX_VISITS)
        .flat_map(|(_, _, facts)| facts);
    for fact in goal.hypotheses.values().chain(uses) {
        if visits == 0 || squares.full() {
            break;
        }
        repeated_products(goal, fact, &mut visits, &mut squares);
    }
    squares.rows
}

#[derive(Default)]
struct Squares {
    attempts: usize,
    rows: Vec<(Polynomial, String)>,
}

impl Squares {
    fn full(&self) -> bool {
        self.rows.len() >= MAX_SQUARES || self.attempts >= MAX_ATTEMPTS
    }

    fn try_factor(&mut self, factor: impl FnOnce() -> Option<(Polynomial, String)>) {
        if self.full() {
            return;
        }
        self.attempts += 1;
        if let Some((factor, text)) = factor()
            && let Some(square) = factor.multiply(&factor)
            && !self.rows.iter().any(|(previous, _)| *previous == square)
        {
            self.rows.push((square, text));
        }
    }
}

fn mixed_terms(target: &Polynomial, squares: &mut Squares) {
    let has_positive_square = |atom: &String| {
        target
            .0
            .get(&vec![atom.clone(), atom.clone()])
            .is_some_and(|coefficient| coefficient.sign() == Sign::Plus)
    };
    for (term, coefficient) in &target.0 {
        if squares.attempts >= MAX_MIXED {
            break;
        }
        let [left, right] = term.as_slice() else {
            continue;
        };
        if left == right || !has_positive_square(left) || !has_positive_square(right) {
            continue;
        }
        squares.try_factor(|| {
            let negative = coefficient.sign() == Sign::Minus;
            let mut factor = Polynomial::atom(left.clone());
            factor.add_term(vec![right.clone()], if negative { -1 } else { 1 }.into())?;
            let op = if negative { "-" } else { "+" };
            Some((factor, format!("({left} {op} {right})")))
        });
    }
}

fn square_monomials(target: &Polynomial, squares: &mut Squares) {
    for (term, coefficient) in &target.0 {
        if squares.full() {
            break;
        }
        if coefficient.sign() != Sign::Plus || term.is_empty() {
            continue;
        }
        let (pairs, remainder) = term.as_chunks::<2>();
        if !remainder.is_empty() || pairs.iter().any(|[a, b]| a != b) {
            continue;
        }
        squares.try_factor(|| {
            let half: Vec<_> = pairs.iter().map(|[a, _]| a.clone()).collect();
            let text = format!("({})", half.join(" * "));
            let mut factor = Polynomial::default();
            factor.add_term(half, 1.into())?;
            Some((factor, text))
        });
    }
}

fn repeated_products(goal: &Obligation, root: &Expr, visits: &mut usize, squares: &mut Squares) {
    let mut pending = vec![root];
    while *visits > 0 && !squares.full() {
        let Some(term) = pending.pop() else {
            break;
        };
        *visits -= 1;
        match term {
            Expr::App(name, args) => {
                if let [left, right] = args.as_slice()
                    && name == "$int.mul"
                    && left == right
                {
                    squares.try_factor(|| Some((polynomial(goal, left)?, rendered(goal, left)?)));
                }
                // LIFO preserves the original rightmost-first priority even
                // when earlier subexpressions contain many cancelling terms.
                pending.extend(args.iter().skip(args.len().saturating_sub(*visits)));
            }
            Expr::Eq(left, right) | Expr::Imp(left, right) | Expr::Or(left, right) => {
                pending.extend([left.as_ref(), right.as_ref()]);
            }
            Expr::Name(_) | Expr::Forall(_, _) | Expr::False => (),
        }
    }
}

#[cfg(test)]
mod tests;
