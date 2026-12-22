use super::super::{polynomial::number, source::sort};
use caffeine_kernel::{Obligation, syntax::Expr};
use serde_json::Value;

pub(super) fn read(goal: &Obligation, node: &Value, depth: usize) -> Option<Expr> {
    let depth = depth.checked_sub(1)?;
    let [tag, name, kind, claimed, args] = node.as_array()?.as_slice() else {
        return None;
    };
    if tag != "app" {
        return None;
    }
    let kind = kind.as_u64()?;
    let args = args.as_array()?;
    if args.len() > 8 {
        return None;
    }
    let args = args
        .iter()
        .map(|arg| read(goal, arg, depth))
        .collect::<Option<Vec<_>>>()?;
    let value = application(name.as_str()?, kind, args)?;
    let recorded = claimed
        .as_str()
        .or_else(|| claimed.get("datatype")?.as_str())?;
    if claimed.get("args").is_some() || sort(goal, &value)? != recorded {
        return None;
    }
    Some(value)
}

fn application(name: &str, kind: u64, args: Vec<Expr>) -> Option<Expr> {
    match (name, kind) {
        ("=", 258) => {
            let [a, b] = <[Expr; 2]>::try_from(args).ok()?;
            Some(Expr::Eq(Box::new(a), Box::new(b)))
        }
        (_, 512) if args.is_empty() => Some(Expr::Name(format!("$int.{}", number(name)?))),
        ("<=", 514) => compare("$int.le", args),
        (">=", 515) => compare("$int.ge", args),
        ("<", 516) => compare("$int.lt", args),
        (">", 517) => compare("$int.gt", args),
        ("+", 518) => fold("$int.add", args),
        ("-", 519 | 520) => minus(args),
        ("*", 521) => fold("$int.mul", args),
        // These heads also have to pass the exact source signature check above.
        (_, 49167 | 2048) if !name.starts_with('$') => {
            if args.is_empty() {
                Some(Expr::Name(name.into()))
            } else {
                Some(Expr::App(name.into(), args))
            }
        }
        _ => None,
    }
}

fn compare(operator: &str, args: Vec<Expr>) -> Option<Expr> {
    (args.len() == 2).then(|| Expr::App(operator.into(), args))
}

fn fold(operator: &str, args: Vec<Expr>) -> Option<Expr> {
    if args.len() < 2 {
        return None;
    }
    args.into_iter()
        .reduce(|lhs, rhs| Expr::App(operator.into(), vec![lhs, rhs]))
}

fn minus(args: Vec<Expr>) -> Option<Expr> {
    let mut args = args.into_iter();
    let first = args.next()?;
    let negative = |e| Expr::App("$int.mul".into(), vec![Expr::Name("$int.-1".into()), e]);
    let Some(second) = args.next() else {
        return Some(negative(first));
    };
    Some(std::iter::once(second).chain(args).fold(first, |acc, rhs| {
        Expr::App("$int.add".into(), vec![acc, negative(rhs)])
    }))
}
