//! Trigger groups are advice only. Check them against the actual case signature.
use super::encode::Ranks;
use caffeine_kernel::{
    Obligation,
    syntax::{Case, Expr, Param},
};
use std::collections::BTreeSet;

#[derive(Default)]
pub(super) struct Prepared<'a> {
    pub binders: &'a [Param],
    pub groups: Vec<Vec<Expr>>,
}

pub(super) fn prepare<'a>(
    groups: &[Vec<Expr>],
    source: &'a [Param],
    formula: &Expr,
    goal: &Obligation,
    case: Option<(&str, &Case)>,
    local: bool,
    ranks: &Ranks,
) -> Result<Prepared<'a>, String> {
    check_prefix(source, formula)?;
    let mut patterns = groups.to_owned();
    for group in &mut patterns {
        let mut seen = BTreeSet::new();
        for expr in group {
            if !matches!(expr, Expr::App(..)) {
                return Err("Expected a function application in a trigger".into());
            }
            let mut names = BTreeSet::new();
            infer(expr, source, goal, case, local, ranks, &mut names)?;
            if names.is_empty() {
                return Err("Each trigger term must mention a binder".into());
            }
            seen.extend(names);
        }
        if seen.is_empty() || seen.len() != source.len() {
            return Err("Each trigger group must cover every outer binder".into());
        }
    }
    Ok(Prepared {
        binders: source,
        groups: patterns,
    })
}

fn check_prefix(source: &[Param], mut formula: &Expr) -> Result<(), String> {
    for param in source {
        match formula {
            Expr::Forall(actual, body) if actual.sort == param.sort => formula = body,
            _ => {
                return Err(format!(
                    "Trigger binder '{}' is missing from the lowered quantifier",
                    param.name
                ));
            }
        }
    }
    Ok(())
}

fn infer(
    expr: &mut Expr,
    source: &[Param],
    goal: &Obligation,
    case: Option<(&str, &Case)>,
    local: bool,
    ranks: &Ranks,
    names: &mut BTreeSet<String>,
) -> Result<String, String> {
    if let Expr::Name(n) = expr {
        if let Some(p) = source.iter().find(|p| p.name == *n) {
            names.insert(n.clone());
            return Ok(p.sort.clone());
        }
        if let Some((var, arm)) = case
            && n == var
        {
            *expr = Expr::App(
                arm.constructor.clone(),
                arm.fields.iter().cloned().map(Expr::Name).collect(),
            );
            return Ok(goal.signatures[&arm.constructor].1.clone());
        }
        if local && let Some(sort) = goal.locals.get(n) {
            return Ok(sort.clone());
        }
        if let Some((args, sort)) = rank(goal, ranks, n)?
            && args.is_empty()
        {
            return Ok(sort);
        }
        return Err(format!("Unknown trigger term '{n}'"));
    }
    let Expr::App(f, args) = expr else {
        return Err("Unsupported trigger expression".into());
    };
    let (domain, range) =
        rank(goal, ranks, f)?.ok_or_else(|| format!("Unknown trigger function '{f}'"))?;
    if args.len() != domain.len() {
        return Err(format!("Wrong trigger arity for '{f}'"));
    }
    for (arg, expected) in args.iter_mut().zip(domain) {
        if infer(arg, source, goal, case, local, ranks, names)? != expected {
            return Err(format!("Wrong argument sort in trigger '{f}'"));
        }
    }
    Ok(range)
}

fn rank(
    goal: &Obligation,
    ranks: &Ranks,
    name: &str,
) -> Result<Option<(Vec<String>, String)>, String> {
    if let Some(rank) = ranks.specialize(name)? {
        return Ok(Some(rank));
    }
    Ok(goal.signatures.get(name).cloned())
}
