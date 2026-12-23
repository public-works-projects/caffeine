//! [BrockschmidtEtAl2017] Brockschmidt et al., Certifying Safety and
//! Termination Proofs for Integer Transition Systems, §4.3, Theorem 8 and
//! Definition 15. Adapt bounded integer descent to a score with a final
//! crossing below zero and combine it with the structural certificates.
//! R-TERM-03 TERM-NUM, local derivation in Numeric.lean (numeric_D_wf,
//! D_group_sound). Fix one ordered family of scores for the whole group.
//! The matrix-only structural checker cannot authorize numeric layers.
mod numeric;

use super::{Member, Relation};
use crate::core::{EXPRESSION_NODES, Env, Locals, Term};
use crate::syntax::{Decl, DeclKind, Level, Param, Pos, ProofKind};
use crate::{Result, Theory, termination};
use numeric::{Bound, Recipe};
use std::collections::BTreeMap;

pub(super) struct Plan {
    layers: Vec<Layer>,
    rank: u32,
}

enum Layer {
    Tree(Level),
    Integer(Term),
}

impl Plan {
    pub(super) fn check(theory: &Theory, decl: &Decl, params: &[Param]) -> Result<Self> {
        let DeclKind::Theorem { proof, .. } = &decl.kind else {
            unreachable!()
        };
        let pos = proof.pos;
        let implicit;
        let (levels, rank) = match &proof.kind {
            ProofKind::Measured { measure, .. } => (measure.levels.as_slice(), measure.rank),
            ProofKind::Induction { var, .. } => {
                let index = params
                    .iter()
                    .position(|p| &p.name == var)
                    .ok_or_else(|| pos.error(format!("unknown induction parameter '{var}'")))?;
                implicit = Level::Param(index);
                (std::slice::from_ref(&implicit), 0)
            }
            _ => {
                return Err(pos.error(format!(
                    "recursive proof '{}' is in a cycle and needs a decrease certificate",
                    decl.name
                )));
            }
        };
        let locals = theory.context(params, decl.pos)?;
        let mut remaining = EXPRESSION_NODES;
        let layers = levels
            .iter()
            .map(|level| layer(level, &theory.env, params, &locals, &mut remaining, pos))
            .collect::<Result<_>>()?;
        Ok(Self { layers, rank })
    }
}

fn layer(
    level: &Level,
    env: &Env,
    params: &[Param],
    locals: &Locals,
    remaining: &mut usize,
    pos: Pos,
) -> Result<Layer> {
    if let Level::Integer(expr) = level {
        let term = env.lower(expr, locals, pos)?;
        if term.sort() != "Int" || term.has_quantifier() {
            return Err(pos.error("a numeric measure must be a quantifier-free Int expression"));
        }
        if !term.fits(0, remaining) {
            return Err(pos.error("measure size or depth limit exceeded"));
        }
        return Ok(Layer::Integer(term));
    }
    let indices = level.indices();
    if indices.is_empty()
        || indices.iter().any(|&i| {
            params
                .get(i)
                .is_none_or(|p| env.constructors(&p.sort).is_none())
        })
    {
        return Err(pos.error("measure positions must select finite-tree datatype parameters"));
    }
    *remaining = remaining
        .checked_sub(indices.len())
        .ok_or_else(|| pos.error("measure size limit exceeded"))?;
    Ok(Layer::Tree(level.clone()))
}

// Validate even those layers that a structural comparison might skip.
pub(super) fn check_shapes(members: &BTreeMap<&str, Member<'_>>, decls: &[&Decl]) -> Result<()> {
    let Some(first) = members.values().find_map(|m| m.measure.as_ref()) else {
        return Ok(()); // Advisory trace, with no proof authority.
    };
    for decl in decls {
        let plan = members[decl.name.as_str()]
            .measure
            .as_ref()
            .expect("checked measure");
        if first.layers.len() != plan.layers.len()
            || !first
                .layers
                .iter()
                .zip(&plan.layers)
                .all(|(a, b)| match (a, b) {
                    (Layer::Tree(x), Layer::Tree(y)) => {
                        std::mem::discriminant(x) == std::mem::discriminant(y)
                    }
                    (Layer::Integer(_), Layer::Integer(_)) => true,
                    _ => false,
                })
        {
            return Err(decl
                .pos
                .error("incompatible decreases levels in a recursive proof group"));
        }
    }
    Ok(())
}

pub(super) struct Endpoint<'a> {
    plan: &'a Plan,
    actuals: BTreeMap<String, Term>,
}

impl Member<'_> {
    pub(super) fn endpoint(&self, arguments: &[Term]) -> Endpoint<'_> {
        Endpoint {
            plan: self.measure.as_ref().expect("checked measure"),
            actuals: self
                .params
                .iter()
                .zip(arguments)
                .map(|(param, term)| (param.name.clone(), term.clone()))
                .collect(),
        }
    }
}

pub(super) type Residual = numeric::Residual<Term>;

impl Endpoint<'_> {
    pub(super) fn decrease(
        &self,
        next: &Self,
        env: &Env,
        rows: &[Vec<Relation>],
        pos: Pos,
    ) -> Result<Residual> {
        let mut tail = if next.plan.rank < self.plan.rank {
            Residual::Solved
        } else {
            Residual::Failed
        };
        let mut pending = Vec::new();
        for (before, after) in self.plan.layers.iter().zip(&next.plan.layers) {
            match (before, after) {
                (Layer::Integer(x), Layer::Integer(y)) => pending.push((x, y)),
                (Layer::Tree(x), Layer::Tree(y)) => {
                    tail = match termination::compare(x, y, rows) {
                        Relation::Same => continue,
                        Relation::Smaller => Residual::Solved,
                        Relation::Unknown => Residual::Failed,
                    };
                    break;
                }
                _ => unreachable!("group shape checked"),
            }
        }
        for (x, y) in pending.into_iter().rev() {
            tail = tail.prepend(env, x.subst(&self.actuals), y.subst(&next.actuals), pos)?;
        }
        Ok(tail)
    }
}

impl Residual {
    fn prepend(self, env: &Env, caller: Term, callee: Term, pos: Pos) -> Result<Self> {
        let bound = |test| match test {
            Bound::CallerFloor => env.int_le(env.int_zero(pos)?, caller.clone(), pos),
            Bound::Strict => env.int_less(callee.clone(), caller.clone(), pos),
            Bound::Weak => env.int_le(callee.clone(), caller.clone(), pos),
        };
        let term = match numeric::prepend(self) {
            Recipe::Check(test) => bound(test)?,
            Recipe::Both(first, second) => and(bound(first)?, bound(second)?),
            Recipe::Either {
                direct: (first, second),
                keep,
                suffix,
            } => Term::disj(
                and(bound(first)?, bound(second)?),
                and(bound(keep)?, suffix),
            ),
        };
        term.require_size(0, pos)?;
        Ok(Self::Claim(term))
    }
}

fn and(a: Term, b: Term) -> Term {
    Term::negate(Term::disj(Term::negate(a), Term::negate(b)))
}

#[cfg(test)]
mod tests;
