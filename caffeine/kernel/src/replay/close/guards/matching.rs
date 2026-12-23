//! R-ORDER-01. For each constructor, refine the branch by equating the
//! scrutinee to that constructor applied to fresh fields. Exhaustiveness
//! follows from the checked datatype. No replacement or descent follows.
//! [BarrettEtAl2007] §§2.1, 3.3–4 (Instantiate, Clash, Split).
use super::{Arm, Replay, Result, Term};
use crate::core::{EXPRESSION_NODES, Env, Locals};
use crate::syntax::{Applied, BranchTest, Constructor, Expr, GuardArm, Pos};
mod coverage;

pub(super) fn resolve<'p>(
    start: &Replay<'_, '_>,
    pos: Pos,
    value: &Expr,
    patterns: &[(String, Vec<String>)],
    arms: &'p [GuardArm],
    remaining: &mut usize,
) -> Result<Vec<Arm<'p>>> {
    if patterns.len() != arms.len() {
        return Err(pos.error("expected exactly one proof arm per match pattern"));
    }
    if arms.len() > BranchTest::MAX_TESTS + 1 {
        return Err(pos.error(format!(
            "too many match arms (maximum {})",
            BranchTest::MAX_TESTS + 1
        )));
    }
    let cx = &start.scope;
    let env = &cx.theory.env;
    let value = env.lower(value, &cx.locals, pos)?;
    let sort = value.sort();
    let constructors = env.constructors(sort).ok_or_else(|| {
        pos.error(format!(
            "match requires a finite-tree datatype, '{sort}' has no checked constructors"
        ))
    })?;
    if constructors.len() > BranchTest::MAX_TESTS + 1 {
        return Err(pos.error("datatype exceeds the match arm limit"));
    }
    // Admission forbids duplicate constructor names. Specialization preserves
    // their owners. Sorting keeps the first missing name deterministic.
    let mut ranked: Vec<_> = constructors
        .iter()
        .map(|ctor| (Applied::owner(&ctor.name), ctor))
        .collect();
    ranked.sort_unstable_by_key(|(name, _)| *name);
    let mut seen = vec![false; ranked.len()];
    let mut result = Vec::with_capacity(arms.len());
    for ((name, fields), source) in patterns.iter().zip(arms) {
        let index = ranked
            .binary_search_by_key(&name.as_str(), |(owner, _)| *owner)
            .map_err(|_| {
                source
                    .pos
                    .error(format!("'{name}' is not a constructor of {sort}"))
            })?;
        // Successful binary search picks a position in ranked and seen.
        if !coverage::claim(&mut seen, index) {
            return Err(source.pos.error(format!("duplicate case '{name}'")));
        }
        let arm = case_arm(start, &value, ranked[index].1, fields, source)?;
        result.push(arm.bounded(remaining)?);
    }
    if let Some((name, _)) = ranked.get(coverage::first_missing(&seen)) {
        return Err(pos.error(format!("missing case '{name}' in match on {sort}")));
    }
    Ok(result)
}

fn case_arm<'p>(
    start: &Replay<'_, '_>,
    value: &Term,
    ctor: &Constructor,
    names: &[String],
    source: &'p GuardArm,
) -> Result<Arm<'p>> {
    let cx = &start.scope;
    let pos = source.pos;
    let fields = match_fields(start, ctor, names, pos)?;
    let mut locals = cx.locals.clone();
    locals.extend(fields.clone());
    let args = names.iter().cloned().map(Expr::Name).collect();
    let constructor = cx
        .theory
        .env
        .lower(&Expr::App(ctor.name.clone(), args), &locals, pos)?;
    if constructor.sort() != value.sort() {
        return Err(pos.error("match constructor has a different sort from the scrutinee"));
    }
    let equality = Term::eq(value.clone(), constructor);
    let link = cx.theory.ordering_guard(&equality);
    let mut guards = vec![equality];
    let dependency = link.map(|(name, relation)| {
        guards.push(relation);
        name
    });
    Ok(Arm {
        name: Applied::owner(&ctor.name).into(),
        source,
        guards,
        fields,
        dependency,
    })
}

fn match_fields(
    start: &Replay<'_, '_>,
    ctor: &Constructor,
    names: &[String],
    pos: Pos,
) -> Result<Locals> {
    if names.len() != ctor.fields.len() {
        return Err(pos.error(format!(
            "expected {} fields, found {}",
            ctor.fields.len(),
            names.len()
        )));
    }
    if names.len() >= EXPRESSION_NODES {
        return Err(pos.error("too many match fields"));
    }
    let mut fields = Locals::new();
    for (name, sort) in names.iter().zip(&ctor.fields) {
        if name.len() > Applied::MAX_BYTES
            || Applied::parse(name).is_none_or(|n| !n.args.is_empty())
            || Env::reserved_numeric_name(name)
        {
            return Err(pos.error(format!("invalid case field name `{name}`")));
        }
        start.require_fresh_branch_field(name, pos)?;
        if fields.insert(name.clone(), sort.clone()).is_some() {
            return Err(pos.error(format!("duplicate case field '{name}'")));
        }
    }
    Ok(fields)
}
