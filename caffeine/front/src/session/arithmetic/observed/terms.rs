use super::super::{polynomial::number, source::sort};
use caffeine_kernel::{Obligation, syntax::Expr};
use caffeine_rational::Budget;
use serde_json::Value;

mod real;

const ANUM: u64 = 512;
const REAL_DIVISION: u64 = 522;
const MAX_ARGS: usize = 8;
const WORK: usize = 1_000_000;

struct Decoded<'a> {
    expression: Expr,
    sort: &'a str,
}

pub(super) fn read(goal: &Obligation, node: &Value, depth: usize) -> Option<Expr> {
    let decoded = read_at(goal, node, depth, &mut Budget::new(WORK))?;
    // Match the source renderer's limits as well as the checked rank of the
    // complete expression. Solver observations remain evidence for search.
    (sort(goal, &decoded.expression)? == decoded.sort).then_some(decoded.expression)
}

fn read_at<'a>(
    goal: &Obligation,
    node: &'a Value,
    depth: usize,
    work: &mut Budget,
) -> Option<Decoded<'a>> {
    work.spend(1).ok()?;
    let depth = depth.checked_sub(1)?;
    let [tag, name, kind, claimed, args] = node.as_array()?.as_slice() else {
        return None;
    };
    if tag != "app" {
        return None;
    }
    let name = name.as_str()?;
    let kind = kind.as_u64()?;
    let (recorded, datatype) = claimed_sort(claimed)?;
    let raw_args = args.as_array()?;
    if raw_args.len() > MAX_ARGS {
        return None;
    }
    let expression = match kind {
        ANUM if raw_args.is_empty() => numeral(name, recorded, work)?,
        ANUM => return None,
        REAL_DIVISION if name == "/" && recorded == "Real" && depth > 0 => {
            real::quotient(raw_args, work)?
        }
        REAL_DIVISION => return None,
        _ => {
            let args = raw_args
                .iter()
                .map(|arg| read_at(goal, arg, depth, work))
                .collect::<Option<Vec<_>>>()?;
            application(goal, name, kind, recorded, datatype, args)?
        }
    };
    Some(Decoded {
        expression,
        sort: recorded,
    })
}

fn claimed_sort(claimed: &Value) -> Option<(&str, bool)> {
    if let Some(name) = claimed.as_str() {
        return Some((name, false));
    }
    let fields = claimed.as_object()?;
    let name = fields.get("datatype")?.as_str()?;
    (fields.len() == 1 && !matches!(name, "Bool" | "Int" | "Real")).then_some((name, true))
}

fn numeral(name: &str, recorded: &str, work: &mut Budget) -> Option<Expr> {
    match recorded {
        "Int" => Some(Expr::Name(format!("$int.{}", number(name)?))),
        "Real" => Some(Expr::Name(format!(
            "$real.{}",
            real::canonical(name, work)?
        ))),
        _ => None,
    }
}

fn application(
    goal: &Obligation,
    name: &str,
    kind: u64,
    recorded: &str,
    datatype: bool,
    args: Vec<Decoded<'_>>,
) -> Option<Expr> {
    match (name, kind) {
        ("=", 258) if recorded == "Bool" => {
            let [a, b] = <[Decoded; 2]>::try_from(args).ok()?;
            if a.sort != b.sort {
                return None;
            }
            Some(Expr::Eq(Box::new(a.expression), Box::new(b.expression)))
        }
        (_, 49167) => opaque(goal, name, recorded, args),
        (_, 2048) if datatype => opaque(goal, name, recorded, args),
        _ => scalar(name, kind, recorded, args),
    }
}

fn opaque(goal: &Obligation, name: &str, recorded: &str, args: Vec<Decoded<'_>>) -> Option<Expr> {
    // These native spellings are never opaque. Reopen only exact user
    // aliases emitted by the encoder, and still require the source rank.
    if matches!(name, "div" | "mod" | "to_int" | "to_real" | "is_int") {
        return None;
    }
    let name = crate::session::encode::source_term(name);
    if name.starts_with('$') {
        return None;
    }
    let expression = if args.is_empty() {
        Expr::Name(name.into())
    } else {
        Expr::App(
            name.into(),
            args.into_iter().map(|arg| arg.expression).collect(),
        )
    };
    (sort(goal, &expression)? == recorded).then_some(expression)
}

fn scalar(name: &str, kind: u64, recorded: &str, args: Vec<Decoded<'_>>) -> Option<Expr> {
    let domain = args.first()?.sort;
    let (prefix, minus_one) = match domain {
        "Int" => ("$int.", "$int.-1"),
        "Real" => ("$real.", "$real.-1/1"),
        _ => return None,
    };
    let result = if (514..=517).contains(&kind) {
        "Bool"
    } else {
        domain
    };
    if result != recorded || args.iter().any(|arg| arg.sort != domain) {
        return None;
    }
    let count = args.len();
    let args = args.into_iter().map(|arg| arg.expression);
    let operator = match (name, kind, count) {
        ("<=", 514, 2) => "le",
        (">=", 515, 2) => "ge",
        ("<", 516, 2) => "lt",
        (">", 517, 2) => "gt",
        ("+", 518, 2..) => "add",
        ("*", 521, 2..) => "mul",
        ("div", 523, 2) if domain == "Int" => "div",
        ("mod", 525, 2) if domain == "Int" => "mod",
        ("-", 520, 1) => return negate(prefix, minus_one, args),
        ("-", 519, 2..) => return subtract(prefix, minus_one, args),
        _ => return None,
    };
    args.reduce(|lhs, rhs| binary(prefix, operator, lhs, rhs))
}

fn negate(prefix: &str, minus_one: &str, mut args: impl Iterator<Item = Expr>) -> Option<Expr> {
    Some(binary(
        prefix,
        "mul",
        Expr::Name(minus_one.into()),
        args.next()?,
    ))
}

fn subtract(prefix: &str, minus_one: &str, mut args: impl Iterator<Item = Expr>) -> Option<Expr> {
    let first = args.next()?;
    Some(args.fold(first, |lhs, rhs| {
        let negative = binary(prefix, "mul", Expr::Name(minus_one.into()), rhs);
        binary(prefix, "add", lhs, negative)
    }))
}

fn binary(prefix: &str, operator: &str, lhs: Expr, rhs: Expr) -> Expr {
    Expr::App(format!("{prefix}{operator}"), vec![lhs, rhs])
}

#[cfg(test)]
mod tests;
