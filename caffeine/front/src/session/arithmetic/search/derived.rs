use super::{Combination, Names, Obligation, Polynomial, SourceRow, rendered};
use crate::session::arithmetic::source::polynomial;
use caffeine_kernel::syntax::Expr;

pub(super) struct Consequence {
    pub(super) name: String,
    pub(super) line: String,
    pub(super) input: Combination,
}

impl Consequence {
    fn new(names: &mut Names<'_>, poly: Polynomial, rule: String) -> Self {
        let name = names.fresh();
        let line = format!("arith {name}: {} by {rule}", poly.display(false));
        let input = Combination::input(name.clone(), poly, 1);
        Self { name, line, input }
    }
}

pub(super) fn rows(
    goal: &Obligation,
    source: &[SourceRow],
    names: &mut Names<'_>,
) -> Vec<Consequence> {
    let premises: Vec<_> = source.iter().filter(|row| row.name != "@goal").collect();
    let mut result = round(&premises, names);
    if let Some(square) = square(goal, names) {
        result.push(square);
    }
    result.extend(products(&premises, names));
    result
}

fn round(source: &[&SourceRow], names: &mut Names<'_>) -> Vec<Consequence> {
    let mut result = Vec::new();
    for premise in source {
        let original = &premise.row.poly;
        let reverse = if premise.row.equality {
            original.scale(&(-1).into())
        } else {
            None
        };
        for row in std::iter::once(original).chain(reverse.iter()) {
            if row.0.keys().any(|term| term.len() > 1) {
                continue;
            }
            if let Some((poly, divisor)) = row.round() {
                let rule = format!("round {} {divisor}", premise.name);
                result.push(Consequence::new(names, poly, rule));
            }
            if result.len() == 8 {
                return result;
            }
        }
    }
    result
}

fn square(goal: &Obligation, names: &mut Names<'_>) -> Option<Consequence> {
    let mut pending = vec![&goal.goal];
    for _ in 0..48 {
        let candidate = pending.pop()?;
        match candidate {
            Expr::Eq(a, b) => pending.extend([a.as_ref(), b.as_ref()]),
            Expr::App(name, args)
                if name == "$int.mul" && args.len() == 2 && args[0] == args[1] =>
            {
                let factor = polynomial(goal, &args[0])?;
                let text = rendered(goal, &args[0])?;
                let poly = factor.multiply(&factor)?;
                return Some(Consequence::new(names, poly, format!("square {text}")));
            }
            Expr::App(_, args) => pending.extend(args.iter()),
            _ => (),
        }
    }
    None
}

fn products(source: &[&SourceRow], names: &mut Names<'_>) -> Vec<Consequence> {
    let candidates: Vec<_> = source
        .iter()
        .filter(|r| !r.row.equality && !r.row.poly.is_constant())
        .take(4)
        .collect();
    let mut result = Vec::new();
    for (index, a) in candidates.iter().enumerate() {
        for b in &candidates[index..] {
            if let Some(poly) = a.row.poly.multiply(&b.row.poly) {
                result.push(Consequence::new(
                    names,
                    poly,
                    format!("product {} {}", a.name, b.name),
                ));
            }
        }
    }
    result
}
