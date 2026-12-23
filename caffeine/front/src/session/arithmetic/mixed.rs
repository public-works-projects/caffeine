//! R-ARITH-08. Inspect one scalar conclusion and a bounded source prefix.
//! These comparisons only choose certificates to submit to replay.
use super::{
    Proof,
    polynomial::number,
    source::{ambient_facts, rendered},
};
use caffeine_kernel::{Obligation, syntax::Expr};
use num_bigint::Sign;

const SCAN_PER_KIND: usize = 32;
const MAX_NODES: usize = 128;
const MAX_DEPTH: usize = 16;
const MAX_BYTES: usize = 2048;
const MAX_LABEL_BYTES: usize = 128;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Relation {
    Equal,
    Weak,
    Strict,
}
use Relation::*;

#[derive(Clone, Copy)]
struct Comparison<'a> {
    left: &'a Expr,
    relation: Relation,
    right: &'a Expr,
}

pub(super) fn propose(
    goal: &Obligation,
    label: &str,
    accept: &mut impl FnMut(&[String]) -> bool,
) -> Option<Proof> {
    let mixed = bounded(&goal.goal)?;
    let target = Comparison::read(&goal.goal)?;
    let text = match &goal.goal {
        Expr::Imp(body, end) if **end == Expr::False => format!("not ({})", rendered(goal, body)?),
        expr => rendered(goal, expr)?,
    };
    let mut try_rule = |rule: &str| {
        let lines = vec![format!("arith {label}: {text} by {rule}")];
        accept(&lines).then_some(lines)
    };

    if mixed && let Some(lines) = try_rule("norm") {
        return Some(lines);
    }
    if target
        .interval()
        .is_some_and(|(x, n)| unary(n, "$mixed.floor") == Some(x))
        && let Some(lines) = try_rule("floor_bounds")
    {
        return Some(lines);
    }
    let rule = from_facts(goal, target)?;
    try_rule(&rule)
}

fn from_facts(goal: &Obligation, target: Comparison<'_>) -> Option<String> {
    let mut intervals = target.floor_intervals();
    for (name, _, expr) in ambient_facts(goal, SCAN_PER_KIND) {
        if name.len() > MAX_LABEL_BYTES || bounded(expr).is_none() {
            continue;
        }
        let Some(fact) = Comparison::read(expr) else {
            continue;
        };
        if cast(target, fact) || cast(fact, target) {
            return Some(format!("cast {name}"));
        }
        if tighten(target, fact) == Some(true) {
            return Some(format!("tighten {name}"));
        }
        if let Some((x, n)) = fact.interval() {
            for interval in intervals.iter_mut().flatten() {
                if (x, n) == interval.terms {
                    match fact.relation {
                        Weak => interval.lower.get_or_insert_with(|| name.clone()),
                        Strict => interval.upper.get_or_insert_with(|| name.clone()),
                        Equal => continue,
                    };
                    if let (Some(lo), Some(hi)) = (&interval.lower, &interval.upper) {
                        return Some(format!("floor_unique {lo} {hi}"));
                    }
                }
            }
        }
    }
    None
}

impl<'a> Comparison<'a> {
    fn read(expr: &'a Expr) -> Option<Self> {
        let (expr, negated) = match expr {
            Expr::Imp(body, end) if **end == Expr::False => (body.as_ref(), true),
            _ => (expr, false),
        };
        let (left, relation, right) = match expr {
            Expr::Eq(a, b) if !negated => (a.as_ref(), Equal, b.as_ref()),
            Expr::App(head, args) => {
                let [a, b] = args.as_slice() else { return None };
                let (domain, op) = head.split_once('.')?;
                if !matches!(domain, "$int" | "$real") {
                    return None;
                }
                let (reverse, strict) = match op {
                    "lt" => (false, true),
                    "le" => (false, false),
                    "gt" => (true, true),
                    "ge" => (true, false),
                    _ => return None,
                };
                let relation = if strict ^ negated { Strict } else { Weak };
                if reverse ^ negated {
                    (b, relation, a)
                } else {
                    (a, relation, b)
                }
            }
            _ => return None,
        };
        Some(Self {
            left,
            relation,
            right,
        })
    }

    fn interval(self) -> Option<(&'a Expr, &'a Expr)> {
        match self.relation {
            Weak => Some((self.right, unary(self.left, "$mixed.real")?)),
            Strict => Some((self.left, predecessor(unary(self.right, "$mixed.real")?)?)),
            Equal => None,
        }
    }

    fn floor_intervals(self) -> [Option<FloorInterval<'a>>; 2] {
        if self.relation != Equal {
            return [None, None];
        }
        [(self.left, self.right), (self.right, self.left)].map(|(floor, n)| {
            Some(FloorInterval {
                terms: (unary(floor, "$mixed.floor")?, n),
                lower: None,
                upper: None,
            })
        })
    }
}

struct FloorInterval<'a> {
    terms: (&'a Expr, &'a Expr),
    lower: Option<String>,
    upper: Option<String>,
}

// MR-CAST uses the same typed operands on both sides of the embedding.
fn cast(ints: Comparison<'_>, reals: Comparison<'_>) -> bool {
    ints.relation == reals.relation
        && unary(reals.left, "$mixed.real") == Some(ints.left)
        && unary(reals.right, "$mixed.real") == Some(ints.right)
}

// MR-ROUND. [SMTLIBRealsInts27], Reals_Ints 2.7, :definition.
// Correct the truncating division to floor before handling strict endpoints.
// The kernel independently computes the bound via its checked literal rules.
fn tighten(goal: Comparison<'_>, fact: Comparison<'_>) -> Option<bool> {
    if goal.relation != Weak || fact.relation == Equal {
        return None;
    }
    let (threshold, operand, expected, endpoint, lower) =
        if let Some(n) = unary(fact.left, "$mixed.real") {
            (fact.right, n, goal.left, goal.right, false)
        } else {
            (
                fact.left,
                unary(fact.right, "$mixed.real")?,
                goal.right,
                goal.left,
                true,
            )
        };
    if operand != expected {
        return None;
    }
    let Expr::Name(threshold) = threshold else {
        return None;
    };
    let Expr::Name(endpoint) = endpoint else {
        return None;
    };
    let endpoint = number(endpoint.strip_prefix("$int.")?)?;
    let (n, d) = threshold.strip_prefix("$real.")?.split_once('/')?;
    let (n, d) = (number(n)?, number(d)?);
    if d.sign() != Sign::Plus {
        return None;
    }
    let mut bound = &n / &d;
    let remainder = n - &bound * d;
    let fractional = remainder.sign() != Sign::NoSign;
    if remainder.sign() == Sign::Minus {
        bound -= 1;
    }
    if lower && (fact.relation == Strict || fractional) {
        bound += 1;
    } else if !lower && fact.relation == Strict && !fractional {
        bound -= 1;
    }
    Some(bound == endpoint)
}

fn unary<'a>(expr: &'a Expr, expected: &str) -> Option<&'a Expr> {
    let Expr::App(head, args) = expr else {
        return None;
    };
    let [argument] = args.as_slice() else {
        return None;
    };
    (head == expected).then_some(argument)
}

fn predecessor(expr: &Expr) -> Option<&Expr> {
    let Expr::App(head, args) = expr else {
        return None;
    };
    let [n, Expr::Name(unit)] = args.as_slice() else {
        return None;
    };
    (head == "$int.add" && unit == "$int.1").then_some(n)
}

fn bounded(expr: &Expr) -> Option<bool> {
    let mut pending = vec![(expr, 1)];
    let (mut nodes, mut bytes) = (MAX_NODES, MAX_BYTES);
    let mut mixed = false;
    while let Some((node, depth)) = pending.pop() {
        nodes = nodes.checked_sub(1)?;
        if depth > MAX_DEPTH {
            return None;
        }
        match node {
            Expr::Name(name) => bytes = bytes.checked_sub(name.len())?,
            Expr::App(head, args) if args.len() <= 8 => {
                bytes = bytes.checked_sub(head.len())?;
                mixed |= matches!(head.as_str(), "$mixed.real" | "$mixed.floor");
                pending.extend(args.iter().map(|arg| (arg, depth + 1)));
            }
            Expr::Eq(a, b) | Expr::Imp(a, b) | Expr::Or(a, b) => {
                pending.extend([(a.as_ref(), depth + 1), (b.as_ref(), depth + 1)]);
            }
            Expr::False => {}
            _ => return None,
        }
    }
    Some(mixed)
}
