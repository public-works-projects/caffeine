//! R-ARITH-06/06b/06c. Bounded, untrusted proposals from authored terms and visible rows.
//! Each pair contributes at most five rows, for a total of at most forty.
mod laws;

use crate::session::arithmetic::{
    polynomial::number,
    source::{identifier, rendered, sort},
};
use caffeine_kernel::{
    Obligation,
    syntax::{Expr, division::Convention},
};
use num_bigint::{BigInt, Sign};

const MAX_PAIRS: usize = 8;
const MAX_PAIR_CHECKS: usize = 24;
const MAX_FACTS: usize = 32;
const MAX_REFERENCE: usize = 128;
const MAX_VISITS: usize = 256;
const MAX_DEPTH: usize = 24;
const MAX_OPERAND_NODES: usize = 48;
const MAX_TEXT: usize = 2048;

pub(super) struct Candidate {
    pub(super) conclusion: Expr,
    pub(super) working: String,
}

struct Fact<'a> {
    reference: String,
    expression: &'a Expr,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Pair<'a> {
    convention: Convention,
    n: &'a Expr,
    d: &'a Expr,
}

fn operation(name: &str) -> Option<(Convention, bool)> {
    for convention in [Convention::Euclid, Convention::Trunc, Convention::Floor] {
        if name == convention.quotient() {
            return Some((convention, true));
        }
        if name == convention.remainder() {
            return Some((convention, false));
        }
    }
    None
}

pub(super) fn candidates(goal: &Obligation) -> Vec<Candidate> {
    let facts: Vec<_> = goal
        .hypotheses
        .iter()
        .take(MAX_FACTS)
        .filter(|(name, _)| name.len() <= MAX_REFERENCE && identifier(name))
        .map(|(name, expression)| Fact {
            reference: name.clone(),
            expression,
        })
        .chain(
            goal.instances
                .iter()
                .take(MAX_FACTS)
                .enumerate()
                .filter_map(|(index, (_, _, statements))| {
                    let [expression] = statements.as_slice() else {
                        return None;
                    };
                    Some(Fact {
                        reference: format!("@{}", index + 1),
                        expression,
                    })
                }),
        )
        .collect();
    let roots = std::iter::once(&goal.goal).chain(facts.iter().map(|fact| fact.expression));
    let mut search = Search {
        goal,
        facts: &facts,
        seen: Vec::new(),
        rows: Vec::new(),
        visits: MAX_VISITS,
        pair_checks: MAX_PAIR_CHECKS,
    };
    for root in roots {
        if search.full() {
            break;
        }
        search.visit(root, MAX_DEPTH);
    }
    search.rows
}

struct Search<'a> {
    goal: &'a Obligation,
    facts: &'a [Fact<'a>],
    seen: Vec<Pair<'a>>,
    rows: Vec<Candidate>,
    visits: usize,
    pair_checks: usize,
}

impl<'a> Search<'a> {
    fn full(&self) -> bool {
        self.visits == 0 || self.seen.len() == MAX_PAIRS || self.pair_checks == 0
    }

    fn visit(&mut self, expr: &'a Expr, depth: usize) {
        if depth == 0 || self.full() {
            return;
        }
        self.visits -= 1;
        match expr {
            Expr::App(name, args) => {
                if let [n, d] = args.as_slice()
                    && let Some((convention, quotient_first)) = operation(name)
                {
                    self.pair(Pair { convention, n, d }, quotient_first);
                }
                for arg in args.iter().take(self.visits) {
                    if self.full() {
                        break;
                    }
                    self.visit(arg, depth - 1);
                }
            }
            Expr::Eq(a, b) | Expr::Imp(a, b) | Expr::Or(a, b) => {
                self.visit(a, depth - 1);
                self.visit(b, depth - 1);
            }
            Expr::Name(_) | Expr::Forall(_, _) | Expr::False => {}
        }
    }

    fn pair(&mut self, pair: Pair<'a>, quotient_first: bool) {
        let Pair { n, d, .. } = pair;
        if !small_operand(n) || !small_operand(d) || self.seen.contains(&pair) {
            return;
        }
        self.pair_checks -= 1;
        let Some(divisor) = evidence(d, self.facts) else {
            return;
        };
        if sort(self.goal, n).as_deref() != Some("Int")
            || sort(self.goal, d).as_deref() != Some("Int")
        {
            return;
        }
        let (Some(n_text), Some(d_text)) = (rendered(self.goal, n), rendered(self.goal, d)) else {
            return;
        };
        if n_text.len() + d_text.len() + 2 > MAX_TEXT {
            return;
        }
        let operand_text = format!("{n_text}, {d_text}");
        self.seen.push(pair);
        laws::emit(&mut self.rows, pair, divisor, quotient_first, &operand_text);
    }
}

fn small_operand(expr: &Expr) -> bool {
    fn visit(expr: &Expr, nodes: &mut usize, bytes: &mut usize, depth: usize) -> Option<()> {
        *nodes = nodes.checked_sub(1)?;
        let depth = depth.checked_sub(1)?;
        match expr {
            Expr::Name(name) => *bytes = bytes.checked_sub(name.len())?,
            Expr::App(name, args) if args.len() <= 8 => {
                *bytes = bytes.checked_sub(name.len())?;
                for arg in args {
                    visit(arg, nodes, bytes, depth)?;
                }
            }
            Expr::Eq(a, b) => {
                visit(a, nodes, bytes, depth)?;
                visit(b, nodes, bytes, depth)?;
            }
            Expr::False => {}
            _ => return None,
        }
        Some(())
    }
    let (mut nodes, mut bytes) = (MAX_OPERAND_NODES, MAX_TEXT);
    visit(expr, &mut nodes, &mut bytes, MAX_DEPTH).is_some()
}

enum Evidence<'a> {
    Unknown,
    Zero(Option<&'a str>),
    Literal(BigInt),
    Earlier(&'a str, Direction),
}

#[derive(Clone, Copy)]
enum Direction {
    Positive,
    Negative,
    Nonzero,
}

fn evidence<'a>(d: &Expr, facts: &'a [Fact<'_>]) -> Option<Evidence<'a>> {
    if matches!(d, Expr::Name(name) if name.starts_with("$int.")) {
        let value = integer(d)?;
        return Some(if value.sign() == Sign::NoSign {
            Evidence::Zero(None)
        } else {
            Evidence::Literal(value)
        });
    }
    let (mut sign, mut nonzero) = (None, None);
    for fact in facts {
        if let Expr::Eq(a, b) = fact.expression
            && zero_equality(d, a, b)
        {
            return Some(Evidence::Zero(Some(&fact.reference)));
        }
        match direction(d, fact.expression) {
            Some(Direction::Nonzero) => {
                nonzero.get_or_insert(Evidence::Earlier(&fact.reference, Direction::Nonzero));
            }
            Some(direction) => {
                sign.get_or_insert(Evidence::Earlier(&fact.reference, direction));
            }
            None => {}
        }
    }
    Some(sign.or(nonzero).unwrap_or(Evidence::Unknown))
}

fn zero(expr: &Expr) -> bool {
    matches!(expr, Expr::Name(name) if name == "$int.0")
}

fn zero_equality(divisor: &Expr, a: &Expr, b: &Expr) -> bool {
    (zero(a) && b == divisor) || (zero(b) && a == divisor)
}

fn direction(divisor: &Expr, formula: &Expr) -> Option<Direction> {
    let strict = |a: &Expr, b: &Expr| match (zero(a) && b == divisor, zero(b) && a == divisor) {
        (true, false) => Some(Direction::Positive),
        (false, true) => Some(Direction::Negative),
        _ => None,
    };
    match formula {
        Expr::App(op, args) => match (op.as_str(), args.as_slice()) {
            ("$int.lt", [a, b]) => strict(a, b),
            ("$int.gt", [a, b]) => strict(b, a),
            _ => None,
        },
        Expr::Imp(test, end) if **end == Expr::False => match test.as_ref() {
            Expr::Eq(a, b) if zero_equality(divisor, a, b) => Some(Direction::Nonzero),
            _ => None,
        },
        _ => None,
    }
}

fn integer(expr: &Expr) -> Option<BigInt> {
    let Expr::Name(name) = expr else { return None };
    let text = name.strip_prefix("$int.")?;
    let digits = text.strip_prefix('-').unwrap_or(text);
    if digits.starts_with('0') && text != "0" {
        return None;
    }
    number(text)
}

fn literal(spelling: &str) -> Expr {
    Expr::Name(format!("$int.{spelling}"))
}

fn binary(head: &str, a: Expr, b: Expr) -> Expr {
    Expr::App(head.into(), vec![a, b])
}

fn equal(a: Expr, b: Expr) -> Expr {
    Expr::Eq(Box::new(a), Box::new(b))
}

#[cfg(test)]
mod tests;
