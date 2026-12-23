//! R-ARITH-06. Bounded, untrusted proposals from authored terms and visible rows.
//! Each pair contributes at most five rows, for a total of at most forty.
use crate::session::arithmetic::{
    polynomial::number,
    source::{identifier, rendered, sort},
};
use caffeine_kernel::{Obligation, syntax::Expr};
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
    seen: Vec<(&'a Expr, &'a Expr)>,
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
                    && matches!(name.as_str(), "$int.div" | "$int.mod")
                {
                    self.pair(n, d, name == "$int.div");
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

    fn pair(&mut self, n: &'a Expr, d: &'a Expr, quotient_first: bool) {
        if !small_operand(n) || !small_operand(d) || self.seen.contains(&(n, d)) {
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
        self.seen.push((n, d));
        emit(&mut self.rows, n, d, divisor, quotient_first, &operand_text);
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
        return (value.sign() != Sign::NoSign).then_some(Evidence::Literal(value));
    }
    let mut nonzero = None;
    for fact in facts {
        match direction(d, fact.expression) {
            Some(Direction::Nonzero) => {
                nonzero.get_or_insert(Evidence::Earlier(&fact.reference, Direction::Nonzero));
            }
            Some(sign) => return Some(Evidence::Earlier(&fact.reference, sign)),
            None => {}
        }
    }
    nonzero
}

fn direction(divisor: &Expr, formula: &Expr) -> Option<Direction> {
    let zero = |e: &Expr| matches!(e, Expr::Name(name) if name == "$int.0");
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
            Expr::Eq(a, b) if (zero(a) && **b == *divisor) || (zero(b) && **a == *divisor) => {
                Some(Direction::Nonzero)
            }
            _ => None,
        },
        _ => None,
    }
}

fn emit(
    rows: &mut Vec<Candidate>,
    n: &Expr,
    d: &Expr,
    evidence: Evidence<'_>,
    quotient_first: bool,
    operands: &str,
) {
    let quotient = binary("$int.div", n.clone(), d.clone());
    let remainder = binary("$int.mod", n.clone(), d.clone());
    if let Evidence::Literal(divisor) = &evidence
        && let Some(dividend) = integer(n)
    {
        let [q, r] = value_rows(&dividend, divisor, &quotient, &remainder, operands);
        rows.extend(if quotient_first { [q, r] } else { [r, q] });
    }
    let (upper, suffix) = bound(d, evidence);
    let identity = equal(
        n.clone(),
        binary(
            "$int.add",
            binary("$int.mul", quotient, d.clone()),
            remainder.clone(),
        ),
    );
    let lower = binary("$int.le", literal("0"), remainder.clone());
    let identity = Some(("identity", identity));
    let lower = Some(("lower", lower));
    let upper = upper.map(|bound| ("upper", binary("$int.lt", remainder, bound)));
    let laws = if quotient_first {
        [identity, lower, upper]
    } else {
        [lower, upper, identity]
    };
    rows.extend(
        laws.into_iter()
            .flatten()
            .map(|(selector, conclusion)| Candidate {
                conclusion,
                working: format!("euclid {selector}({operands}){suffix}"),
            }),
    );
}

fn bound(divisor: &Expr, evidence: Evidence<'_>) -> (Option<Expr>, String) {
    match evidence {
        Evidence::Literal(value) => (Some(literal(&value.magnitude().to_string())), String::new()),
        Evidence::Earlier(reference, sign) => {
            let upper = match sign {
                Direction::Positive => Some(divisor.clone()),
                Direction::Negative => Some(binary("$int.mul", literal("-1"), divisor.clone())),
                Direction::Nonzero => None,
            };
            (upper, format!(" from {reference}"))
        }
    }
}

fn value_rows(
    n: &BigInt,
    d: &BigInt,
    quotient: &Expr,
    remainder: &Expr,
    operands: &str,
) -> [Candidate; 2] {
    let (q, r) = signed_pair(n, d);
    let q = q.to_string();
    let r = r.to_string();
    [("quotient", quotient, &q), ("remainder", remainder, &r)].map(
        |(selector, application, result)| Candidate {
            conclusion: equal(application.clone(), literal(result)),
            working: format!("euclid {selector}({operands}, {q}, {r})"),
        },
    )
}

// [Boute1992] Raymond T. Boute, The Euclidean Definition of the Functions
// div and mod (1992), §2.4. Correct the truncating pair when its remainder is
// negative. The signed divisor determines the direction of the quotient shift.
fn signed_pair(n: &BigInt, d: &BigInt) -> (BigInt, BigInt) {
    let mut q = n / d;
    let mut r = n - &q * d;
    if r.sign() == Sign::Minus {
        if d.sign() == Sign::Minus {
            q += 1;
            r -= d;
        } else {
            q -= 1;
            r += d;
        }
    }
    (q, r)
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
