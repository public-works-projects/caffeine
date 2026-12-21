//! Bidirectional checking. Applications synthesize a formula. Introductions,
//! congruence and induction check against a known goal.
mod export;
mod induction;

pub(super) use export::collect;

use crate::core::{Locals, Term};
use crate::syntax::{Decl, Expr, Param, Pos, Proof, ProofKind};
use crate::{Names, Result, Theory};
use std::collections::BTreeMap;

pub(super) struct Checked {
    pub conclusion: Term,
    pub direct: Names,
    pub obligations: Vec<String>,
}

#[derive(Clone)]
struct Evidence {
    formula: Term,
    used: Names,
}

impl Evidence {
    fn local(formula: Term) -> Self {
        Self {
            formula,
            used: Names::new(),
        }
    }
}

#[derive(Clone)]
struct Context<'a> {
    theory: &'a Theory,
    locals: Locals,
    proofs: BTreeMap<String, Evidence>,
}

pub(super) fn check(
    theory: &Theory,
    d: &Decl,
    params: &[Param],
    requires: &[(String, Expr)],
    goal: &Expr,
    proof: &Proof,
) -> Result<Checked> {
    let (cx, goal, mut log) = prepare(theory, d, params, requires, goal)?;
    let direct = if matches!(proof.kind, ProofKind::Induction { .. }) {
        let mut used = Names::new();
        cx.induction_cases(proof, &goal, &mut log, |case_cx, case, goal, branch| {
            used.extend(case_cx.prove(&case.proof, goal, branch)?);
            Ok(())
        })?;
        used
    } else {
        cx.prove(proof, &goal, &mut log)?
    };
    let conclusion = requires.iter().rev().fold(goal, |body, (name, _)| {
        Term::imp(cx.proofs[name].formula.clone(), body)
    });
    Ok(Checked {
        conclusion,
        direct,
        obligations: log,
    })
}

fn prepare<'a>(
    theory: &'a Theory,
    d: &Decl,
    params: &[Param],
    requires: &[(String, Expr)],
    goal: &Expr,
) -> Result<(Context<'a>, Term, Vec<String>)> {
    let mut cx = Context {
        theory,
        locals: theory.context(params, d.pos)?,
        proofs: BTreeMap::new(),
    };
    let goal = theory.formula(goal, &cx.locals, d.pos)?;
    let mut log = vec![];
    for p in params {
        log.push(format!("parameter {} : {}", p.name, p.sort));
    }
    for (name, expr) in requires {
        cx.fresh(name, d.pos)?;
        let formula = theory.formula(expr, &cx.locals, d.pos)?;
        log.push(format!("assume {name} : {formula}"));
        cx.proofs.insert(name.clone(), Evidence::local(formula));
    }
    log.push(format!("goal {goal}"));
    Ok((cx, goal, log))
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

    fn norm(&self, t: &Term, pos: Pos) -> Result<Term> {
        self.theory.env.norm(t, pos)
    }

    fn verify(&self, actual: &Term, expected: &Term, pos: Pos) -> Result<()> {
        if actual == expected || self.norm(actual, pos)? == self.norm(expected, pos)? {
            return Ok(());
        }
        Err(pos.error(format!("expected {expected}, found {actual}")))
    }

    fn prove(&self, p: &Proof, goal: &Term, log: &mut Vec<String>) -> Result<Names> {
        use ProofKind::*;
        let pos = p.pos;
        match &p.kind {
            Block(steps, last) => {
                let mut inner = self.clone();
                for (name, value) in steps {
                    inner.fresh(name, value.pos)?;
                    let evidence = inner.infer(value, log)?;
                    log.push(format!("have {name} : {}", evidence.formula));
                    inner.proofs.insert(name.clone(), evidence);
                }
                inner.prove(last, goal, log)
            }
            Apply(..) => {
                let e = self.infer(p, log)?;
                self.verify(&e.formula, goal, pos)?;
                Ok(e.used)
            }
            Refl => {
                let target = self.norm(goal, pos)?;
                let (a, b) = target
                    .as_eq()
                    .ok_or_else(|| pos.error(format!("refl needs an equality, found {goal}")))?;
                self.verify(a, b, pos)?;
                Ok(Names::new())
            }
            OrLeft(sub) | OrRight(sub) => {
                let target = self.norm(goal, pos)?;
                let (a, b) = target.as_or().ok_or_else(|| {
                    pos.error(format!(
                        "expected a disjunction for this introduction, found {goal}"
                    ))
                })?;
                self.prove(sub, if matches!(p.kind, OrLeft(_)) { a } else { b }, log)
            }
            Fun(binders, body) => {
                let mut inner = self.clone();
                let mut target = goal.clone();
                for name in binders {
                    inner.fresh(name, pos)?;
                    let ty = inner.norm(&target, pos)?;
                    if let Some(sort) = ty.as_forall() {
                        // Fresh in the entire context, including all open assumptions.
                        inner.locals.insert(name.clone(), sort.to_string());
                        let local =
                            self.theory
                                .env
                                .lower(&Expr::Name(name.clone()), &inner.locals, pos)?;
                        target = ty.instantiate(&local);
                    } else if let Some((premise, conclusion)) = ty.as_imp() {
                        inner
                            .proofs
                            .insert(name.clone(), Evidence::local(premise.clone()));
                        target = conclusion.clone();
                    } else {
                        return Err(pos.error(format!("cannot introduce '{name}' into {target}")));
                    }
                }
                inner.prove(body, &target, log)
            }
            Congr(f, slots, proofs) => self.congruence(f, slots, proofs, goal, pos, log),
            Induction { .. } => Err(pos.error("induction must be the outer proof of the theorem")),
            Auto { .. } => Err(unresolved_auto(pos)),
        }
    }

    fn infer(&self, p: &Proof, log: &mut Vec<String>) -> Result<Evidence> {
        if matches!(p.kind, ProofKind::Auto { .. }) {
            return Err(unresolved_auto(p.pos));
        }
        let ProofKind::Apply(name, groups) = &p.kind else {
            return Err(p.pos.error(
                "this proof needs an expected goal; use it in an exact step or as an argument",
            ));
        };
        let mut evidence = if let Some(local) = self.proofs.get(name) {
            local.clone()
        } else if let Some(fact) = self.theory.facts.get(name) {
            Evidence {
                formula: fact.statement.clone(),
                used: Names::from([name.clone()]),
            }
        } else {
            return Err(p.pos.error(format!("unknown proof '{name}' (only earlier declarations and local hypotheses are available)")));
        };
        for group in groups {
            if group.is_empty() {
                return Err(p.pos.error(format!("empty argument group on '{name}'")));
            }
            for arg in group {
                let pos = arg.pos;
                // Preserve named premises in diagnostics. Unfold only if the
                // connective is hidden behind a checked definition.
                let f = &evidence.formula;
                let expanded;
                let head = if f.as_forall().is_some() || f.as_imp().is_some() {
                    f
                } else {
                    expanded = self.norm(f, pos)?;
                    &expanded
                };
                evidence.formula = if let Some(sort) = head.as_forall() {
                    let value = self.theory.env.lower(&as_expr(arg)?, &self.locals, pos)?;
                    if value.sort() != sort {
                        return Err(pos.error(format!(
                            "'{name}' expects sort {sort}, found {} for {value}",
                            value.sort()
                        )));
                    }
                    head.instantiate(&value)
                } else if let Some((premise, conclusion)) = head.as_imp() {
                    let used = self.prove(arg, premise, log).map_err(|mut e| {
                        e.message =
                            format!("applying '{name}' requires {premise}\n  {}", e.message);
                        e
                    })?;
                    evidence.used.extend(used);
                    conclusion.clone()
                } else {
                    return Err(pos.error(format!("'{name}' has no further arguments at {f}")));
                };
            }
        }
        Ok(evidence)
    }

    fn congruence(
        &self,
        f: &str,
        slots: &[Option<Expr>],
        proofs: &[Proof],
        goal: &Term,
        pos: Pos,
        log: &mut Vec<String>,
    ) -> Result<Names> {
        let target = self.norm(goal, pos)?;
        let err = || {
            pos.error(format!(
                "congr expects an equality of two applications of '{f}', found {target}"
            ))
        };
        let (lhs, rhs) = target.as_eq().ok_or_else(err)?;
        let (l, xs) = lhs.as_app().ok_or_else(err)?;
        let (r, ys) = rhs.as_app().ok_or_else(err)?;
        if l != f || r != f || xs.len() != slots.len() || ys.len() != slots.len() {
            return Err(err());
        }
        if slots.iter().filter(|s| s.is_none()).count() != proofs.len() {
            return Err(pos.error("congr needs exactly one equality proof per '_'"));
        }
        let mut evidence = proofs.iter();
        let mut used = Names::new();
        for ((x, y), slot) in xs.iter().zip(ys).zip(slots) {
            if let Some(term) = slot {
                let fixed = self.theory.env.lower(term, &self.locals, pos)?;
                self.verify(x, &fixed, pos)?;
                self.verify(y, &fixed, pos)?;
            } else {
                // Same declared function and argument index imply matching sorts.
                let premise = Term::eq(x.clone(), y.clone());
                let p = evidence.next().expect("hole count checked");
                used.extend(self.prove(p, &premise, log)?);
            }
        }
        Ok(used)
    }
}

// A proof application can carry both term and deduction arguments. Only
// first-order names and function applications inhabit a term position.
fn as_expr(p: &Proof) -> Result<Expr> {
    if matches!(p.kind, ProofKind::Auto { .. }) {
        return Err(unresolved_auto(p.pos));
    }
    if let ProofKind::Apply(name, groups) = &p.kind {
        match groups.as_slice() {
            [] => return Ok(Expr::Name(name.clone())),
            [args] => {
                return Ok(Expr::App(
                    name.clone(),
                    args.iter().map(as_expr).collect::<Result<_>>()?,
                ));
            }
            _ => {}
        }
    }
    Err(p.pos.error("expected a first-order term"))
}

fn unresolved_auto(pos: Pos) -> crate::syntax::Error {
    pos.error("unresolved auto requires an explicit proof before independent checking")
}
