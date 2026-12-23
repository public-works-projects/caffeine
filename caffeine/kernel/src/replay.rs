//! Build the typed context, discharge each close and record its dependencies.
mod close;
mod export;
mod induction;

pub(super) use close::{collect_cases, collect_group_cases, scope_at};

use crate::core::{Locals, Term};
use crate::groups::{Group, Scope};
use crate::syntax::{Decl, DeclKind, Expr, Param, Pos, Proof, ProofKind};
use crate::{CheckFailure, CheckResult, Names, OpenGoal, Result, Theory, close as close_statement};
use close::{Leaf, Outcome};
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
    arm_heads: Names,
    group: Option<Scope<'a>>,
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
    check_prepared(d, proof, prepare(theory, d, params, requires, goal)?)
}

pub(super) fn check_in_group(theory: &Theory, d: &Decl, group: &Group<'_>) -> CheckResult<Checked> {
    let (prepared, proof) = prepare_group(theory, d, group)?;
    check_prepared(d, proof, prepared)
}

pub(super) fn trace_group_cases(theory: &Theory, d: &Decl, group: &Group<'_>) -> Result<()> {
    let (
        Prepared {
            cx, goal, mut log, ..
        },
        proof,
    ) = prepare_group(theory, d, group)?;
    cx.visit_cases(proof, &goal, &mut log, |scope, _, proof, goal, _| {
        scope.close_outcome(proof, goal).map(|_| ())
    })
}

fn prepare_group<'a>(
    theory: &'a Theory,
    d: &'a Decl,
    group: &'a Group<'a>,
) -> Result<(Prepared<'a>, &'a Proof)> {
    let DeclKind::Theorem {
        params,
        requires,
        goal,
        proof,
    } = &d.kind
    else {
        return Err(d.pos.error("expected a proof group member"));
    };
    let mut prepared = prepare_statement(theory, d, params, requires, goal)?;
    prepared.cx.group = Some(group.scope(theory, &d.name, &prepared.cx.locals)?);
    Ok((prepared, proof))
}

fn check_prepared(d: &Decl, proof: &Proof, prepared: Prepared<'_>) -> CheckResult<Checked> {
    let Prepared {
        cx,
        goal,
        mut log,
        statement,
    } = prepared;
    let mut direct = Names::new();
    let mut first_open: Option<OpenGoal> = None;
    cx.visit_cases(
        proof,
        &goal,
        &mut log,
        |scope, case, proof, goal, branch| {
            let pos = proof.pos;
            match scope.close_outcome(proof, goal)? {
                Outcome::Checked(used) => direct.extend(used),
                Outcome::Open(open) => {
                    let arm = crate::OpenArm {
                        error: open_error(case, open.goal_at(pos), open.message, branch),
                        case: case.map(str::to_owned),
                        assignment: open.assignment,
                    };
                    if let Some(first) = &mut first_open {
                        first.other_arms.push(arm);
                    } else {
                        first_open = Some(OpenGoal {
                            error: arm.error,
                            theorem: d.name.clone(),
                            case: arm.case,
                            assignment: arm.assignment.map(Box::new),
                            other_arms: Vec::new(),
                        });
                    }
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
    Ok(prepare_statement(theory, decl, params, requires, goal)?.statement)
}

fn case_label(name: &str) -> String {
    if name.starts_with("case ") {
        name.to_owned()
    } else {
        format!("case {name}")
    }
}

fn open_error(
    case: Option<&str>,
    pos: Pos,
    reason: String,
    context: &[String],
) -> crate::syntax::Error {
    match case {
        Some(name) => pos.error(format!(
            "{}: open goal: {reason}\n  {}",
            case_label(name),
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
    crate::groups::validate_annotation(theory, d, params)?;
    prepare_statement(theory, d, params, requires, goal)
}

fn prepare_statement<'a>(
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
        arm_heads: Names::new(),
        group: None,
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
        if name.contains(['[', ']', ','])
            || self.locals.contains_key(name)
            || self.proofs.contains_key(name)
            || self.theory.known(name)
            || self
                .group
                .as_ref()
                .is_some_and(|g| g.statement(name).is_some())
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
        mut visit: impl FnMut(
            &Context<'_>,
            Option<&str>,
            Leaf<'_>,
            &Term,
            &mut Vec<String>,
        ) -> Result<()>,
    ) -> Result<()> {
        let proof = proof.body();
        match &proof.kind {
            ProofKind::Todo => Err(proof.pos.error("todo is not a proof")),
            ProofKind::Measured { .. } => Err(proof.pos.error("expected a single proof measure")),
            ProofKind::Guarded { .. } => self.guard_cases(proof, goal, log, visit),
            ProofKind::Close { .. } => visit(self, None, Leaf::new(proof, None)?, goal, log),
            ProofKind::Induction { close, .. } | ProofKind::Match { close, .. } => self
                .induction_cases(proof, goal, log, |cx, case, goal, branch| {
                    let leaf = Leaf::new(&case.proof, close.then_some(case.pos))?;
                    visit(cx, Some(&case.constructor), leaf, goal, branch)
                }),
        }
    }
}
