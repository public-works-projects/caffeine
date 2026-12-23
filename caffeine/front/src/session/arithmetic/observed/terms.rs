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
    if claimed.get("args").is_some()
        || (matches!(recorded, "Int" | "Bool") && !claimed.is_string())
        || sort(goal, &value)? != recorded
    {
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
        ("<=", 514) => binary("$int.le", args),
        (">=", 515) => binary("$int.ge", args),
        ("<", 516) => binary("$int.lt", args),
        (">", 517) => binary("$int.gt", args),
        ("+", 518) => fold("$int.add", args),
        ("-", 519 | 520) => minus(args),
        ("*", 521) => fold("$int.mul", args),
        ("div", 523) => binary("$int.div", args),
        ("mod", 525) => binary("$int.mod", args),
        // These heads also have to pass the exact source signature check above.
        (_, 49167 | 2048) if !matches!(name, "div" | "mod") => {
            let name = crate::session::encode::source_term(name);
            if name.starts_with('$') {
                return None;
            }
            if args.is_empty() {
                Some(Expr::Name(name.into()))
            } else {
                Some(Expr::App(name.into(), args))
            }
        }
        _ => None,
    }
}

fn binary(operator: &str, args: Vec<Expr>) -> Option<Expr> {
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::parse;
    use caffeine_kernel::close_cases;
    use serde_json::json;

    #[test]
    fn only_native_binary_integer_division_has_euclidean_meaning() {
        let doc = parse(
            "function div(Int, Int) -> Int\nfunction mod(Int, Int) -> Int\n\
             spec demo(n: Int) { true }\nproof demo { close }",
        )
        .unwrap();
        let goal = close_cases(&doc.decls, "demo").unwrap().remove(0).goal;
        let x = json!(["app", "n", 49167, "Int", []]);
        let d = json!(["app", "-5", 512, "Int", []]);
        let bin = |name: &str, kind: u64| json!(["app", name, kind, "Int", [x, d]]);
        let head = |node: &Value| {
            let Expr::App(name, _) = read(&goal, node, 16)? else {
                return None;
            };
            Some(name)
        };
        for (op, kind, swapped) in [("div", 523, 525), ("mod", 525, 523)] {
            assert_eq!(head(&bin(op, kind)), Some(format!("$int.{op}")));
            let alias = format!("$caffeine.user.{op}");
            assert_eq!(head(&bin(&alias, 49167)), Some(op.into()));
            for wrong in [522, 524, 49167, swapped] {
                assert!(head(&bin(op, wrong)).is_none());
            }
            for node in [
                bin(&alias, kind),
                json!(["app", op, kind, "Real", [x, d]]),
                json!(["app", op, kind, {"datatype":"Int"}, [x, d]]),
                json!(["app", op, kind, "Int", [x]]),
                json!(["app", op, kind, "Int", [x, d, x]]),
                json!(["app", op, kind, "Int", [x, ["app", "0", 512, "Real", []]]]),
            ] {
                assert!(head(&node).is_none(), "{node}");
            }
        }
    }
}
