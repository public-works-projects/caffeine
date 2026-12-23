//! Trigger groups are advice only. Check them against the actual case signature.
use super::encode::{Ranks, scalar};
use caffeine_kernel::{
    Obligation,
    syntax::{Applied, Case, Expr, Param, word},
};
use std::collections::BTreeSet;

#[derive(Default)]
pub(super) struct Prepared<'a> {
    pub binders: &'a [Param],
    pub groups: Vec<Vec<Expr>>,
}

#[derive(Clone, Copy)]
pub(super) struct Arm<'a> {
    pub scrutinee: &'a Param,
    pub case: &'a Case,
}

pub(super) fn prepare<'a>(
    groups: &[Vec<Expr>],
    source: &'a [Param],
    formula: &Expr,
    goal: &Obligation,
    case: Option<Arm<'_>>,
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
    case: Option<Arm<'_>>,
    local: bool,
    ranks: &Ranks,
    names: &mut BTreeSet<String>,
) -> Result<String, String> {
    if let Expr::Name(n) = expr {
        if let Some((width, _)) = word::literal(n) {
            return Ok(format!("Word[{width}]"));
        }
        if let Some(p) = source.iter().find(|p| p.name == *n) {
            names.insert(n.clone());
            return Ok(p.sort.clone());
        }
        if let Some(arm) = case
            && *n == arm.scrutinee.name
        {
            let (instance, range) = case_instance(arm, goal, ranks)?;
            *expr = instance;
            return Ok(range);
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
    if f.starts_with("$scalar.") || word::operator(f).is_some() {
        let sorts = args
            .iter_mut()
            .map(|arg| infer(arg, source, goal, case, local, ranks, names))
            .collect::<Result<Vec<_>, _>>()?;
        if let Some(operator) = word::operator(f) {
            return word_result(operator, &sorts);
        }
        let (fixed, sort) = scalar::lower(f, std::mem::take(args), &sorts)?;
        *expr = fixed;
        return Ok(sort);
    }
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

// FW-RANK. A trigger does not go through ordinary term lowering.
fn word_result(operator: &str, operands: &[String]) -> Result<String, String> {
    let [a, b] = operands else {
        return Err(format!("Wrong trigger arity for '{operator}'"));
    };
    if word::width(a).is_none() || a != b {
        return Err(format!(
            "Trigger '{operator}' needs two words of the same width"
        ));
    }
    Ok(match operator {
        "wordAdd" | "wordSub" => a.clone(),
        _ => "Bool".into(),
    })
}

fn case_instance(arm: Arm<'_>, goal: &Obligation, ranks: &Ranks) -> Result<(Expr, String), String> {
    let sort = &arm.scrutinee.sort;
    let applied = Applied::parse(sort).ok_or("Invalid match scrutinee sort")?;
    let actuals = applied
        .args
        .iter()
        .copied()
        .map(str::to_owned)
        .collect::<Vec<_>>();
    let head = Applied::key(&arm.case.constructor, &actuals);
    let (domain, range) = rank(goal, ranks, &head)?
        .ok_or_else(|| format!("Missing checked rank for case constructor '{head}'"))?;
    let fields = &arm.case.fields;
    if &range != sort
        || fields.len() != domain.len()
        || fields
            .iter()
            .zip(&domain)
            .any(|(field, ty)| goal.locals.get(field) != Some(ty))
    {
        return Err(format!(
            "Invalid specialization of case constructor '{head}'"
        ));
    }
    // The query declares each case field as a constant. Use a nullary
    // application so the encoder keeps it free when a trigger binder
    // has the same source spelling.
    let fields = fields
        .iter()
        .map(|field| Expr::App(field.clone(), Vec::new()))
        .collect();
    Ok((Expr::App(head, fields), range))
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
