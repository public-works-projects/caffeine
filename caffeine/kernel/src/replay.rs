//! Build the typed context, discharge each close and record its dependencies.
mod close;
mod export;
mod induction;

pub(super) use close::collect_cases;

use crate::core::{Locals, Term};
use crate::syntax::{Decl, Expr, Param, Pos, Proof, ProofKind};
use crate::{CheckFailure, CheckResult, Names, OpenGoal, Result, Theory, close as close_statement};
use close::Outcome;
use std::collections::BTreeMap;

pub(super) struct Checked {
    pub statement: Term,
    pub direct: Names,
    pub obligations: Vec<String>,
}

#[derive(Clone)]
struct Context<'a> {
    theory: &'a Theory,
    locals: Locals,
    proofs: BTreeMap<String, Term>,
    premise_order: Vec<String>,
}

struct Prepared<'a> {
    cx: Context<'a>,
    goal: Term,
    statement: Term,
    log: Vec<String>,
}

pub(super) fn check(
    theory: &Theory,
    d: &Decl,
    params: &[Param],
    requires: &[(String, Expr)],
    goal: &Expr,
    proof: &Proof,
) -> CheckResult<Checked> {
    let Prepared {
        cx,
        goal,
        mut log,
        statement,
    } = prepare(theory, d, params, requires, goal)?;
    let mut direct = Names::new();
    let mut first_open = None;
    cx.visit_cases(
        proof,
        &goal,
        &mut log,
        |scope, case, proof, goal, branch| {
            match scope.close_outcome(proof, goal)? {
                Outcome::Checked(used) => direct.extend(used),
                Outcome::Open(open) => {
                    first_open.get_or_insert_with(|| OpenGoal {
                        error: open_error(case, proof.pos, open.message, branch),
                        theorem: d.name.clone(),
                        case: case.map(str::to_owned),
                        assignment: open.assignment,
                    });
                }
            }
            Ok(())
        },
    )?;
    if let Some(error) = first_open {
        return Err(CheckFailure::Open(error));
    }
    Ok(Checked {
        statement,
        direct,
        obligations: log,
    })
}

pub(super) fn assumption(
    theory: &Theory,
    decl: &Decl,
    params: &[Param],
    requires: &[(String, Expr)],
    goal: &Expr,
) -> Result<Term> {
    Ok(prepare(theory, decl, params, requires, goal)?.statement)
}

fn open_error(
    case: Option<&str>,
    pos: Pos,
    reason: String,
    context: &[String],
) -> crate::syntax::Error {
    match case {
        Some(name) => pos.error(format!(
            "case {name}: open goal: {reason}\n  {}",
            context.join("\n  ")
        )),
        None => pos.error(format!("open goal: {reason}")),
    }
}

fn prepare<'a>(
    theory: &'a Theory,
    d: &Decl,
    params: &[Param],
    requires: &[(String, Expr)],
    goal: &Expr,
) -> Result<Prepared<'a>> {
    let mut cx = Context {
        theory,
        locals: theory.context(params, d.pos)?,
        proofs: BTreeMap::new(),
        premise_order: Vec::new(),
    };
    let goal = theory.formula(goal, &cx.locals, d.pos)?;
    goal.require_size(params.len() + requires.len(), d.pos)?;
    for (name, expr) in requires {
        cx.fresh(name, d.pos)?;
        let formula = theory.formula(expr, &cx.locals, d.pos)?;
        cx.proofs.insert(name.clone(), formula);
        cx.premise_order.push(name.clone());
    }
    let body = cx
        .premise_order
        .iter()
        .rev()
        .fold(goal.clone(), |body, name| {
            Term::imp(cx.proofs[name].clone(), body)
        });
    let statement = close_statement(params, body, d.pos)?;
    let log = params
        .iter()
        .map(|p| format!("parameter {} : {}", p.name, p.sort))
        .chain(
            cx.premise_order
                .iter()
                .map(|name| format!("assume {name} : {}", cx.proofs[name])),
        )
        .chain(std::iter::once(format!("goal {goal}")))
        .collect();
    Ok(Prepared {
        cx,
        goal,
        statement,
        log,
    })
}

impl Context<'_> {
    fn fresh(&self, name: &str, pos: Pos) -> Result<()> {
        if self.locals.contains_key(name)
            || self.proofs.contains_key(name)
            || self.theory.known(name)
        {
            return Err(pos.error(format!("'{name}' is already in scope, choose a fresh name")));
        }
        Ok(())
    }

    fn visit_cases(
        &self,
        proof: &Proof,
        goal: &Term,
        log: &mut Vec<String>,
        mut visit: impl FnMut(&Self, Option<&str>, &Proof, &Term, &mut Vec<String>) -> Result<()>,
    ) -> Result<()> {
        match &proof.kind {
            ProofKind::Todo => Err(proof.pos.error("todo is not a proof")),
            ProofKind::Close { .. } => visit(self, None, proof, goal, log),
            ProofKind::Induction { var, cases } => self.induction_cases(
                var,
                cases,
                proof.pos,
                goal,
                log,
                |cx, case, goal, branch| {
                    visit(cx, Some(&case.constructor), &case.proof, goal, branch)
                },
            ),
        }
    }
}
