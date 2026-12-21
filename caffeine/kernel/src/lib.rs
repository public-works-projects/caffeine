//! Independent checking of a closed, ordered sequence of Caffeine declarations.
#![forbid(unsafe_code)]

mod core;
mod replay;
pub mod syntax;

use crate::core::{Env, Locals, Term};
use crate::syntax::{Decl, DeclKind, Error, Expr, Param, Pos};
use std::collections::{BTreeMap, BTreeSet};

type Result<T> = std::result::Result<T, Error>;
type Names = BTreeSet<String>;

/// A report is output only. The checker never accepts a report as a premise.
#[derive(Debug)]
pub struct Report {
    pub name: String,
    pub statement: String,
    pub direct: Vec<String>,
    pub axioms: Vec<String>,
    pub dependencies: Vec<String>,
    pub obligations: Vec<String>,
}

/// An open sequent for untrusted discovery. It never counts as a proof.
#[derive(Clone, Debug)]
pub struct Obligation {
    pub theorem: String,
    pub case: Option<String>,
    pub locals: BTreeMap<String, String>,
    pub globals: BTreeMap<String, Expr>,
    pub hypotheses: BTreeMap<String, Expr>,
    pub goal: Expr,
    pub original: String,
    pub signatures: BTreeMap<String, (Vec<String>, String)>,
    /// Visible names that a generated binder or proof label must avoid.
    pub reserved: BTreeSet<String>,
}

/// Inspection of the original case and its submitted ground proof.
/// These reports are display artifacts and carry no authority during replay.
#[derive(Clone, Debug)]
pub struct CloseCase {
    pub goal: Obligation,
    pub open: Option<String>,
    pub steps: Vec<String>,
    /// Ground facts and local witnesses contributed by each validated use.
    pub effects: Vec<String>,
    /// Local premises that the ground checker skips because they contain quantifiers.
    pub omitted: Vec<String>,
}

struct Fact {
    statement: Term,
    // None marks an axiom. A theorem may have an empty set of premises.
    premises: Option<Names>,
}

#[derive(Default)]
struct Theory {
    env: Env,
    facts: BTreeMap<String, Fact>,
}

impl Theory {
    fn dependencies(&self, direct: &Names, reserved: &Names) -> (Vec<String>, Vec<String>) {
        let mut pending = direct.clone();
        let mut seen = Names::new();
        let mut axioms = Vec::new();
        let mut lines = Vec::new();
        while let Some(name) = pending.pop_first() {
            if !seen.insert(name.clone()) {
                continue;
            }
            let fact = &self.facts[&name];
            match &fact.premises {
                None => {
                    lines.push(format!(
                        "axiom {name} : {}",
                        fact.statement.display_in(reserved)
                    ));
                    axioms.push(name);
                }
                Some(premises) => {
                    pending.extend(premises.iter().cloned());
                    let names = premises.iter().cloned().collect::<Vec<_>>().join(", ");
                    lines.push(if names.is_empty() {
                        format!("theorem {name} uses no named premises")
                    } else {
                        format!("theorem {name} uses {names}")
                    });
                }
            }
        }
        axioms.sort();
        (axioms, lines)
    }

    fn known(&self, name: &str) -> bool {
        self.env.known(name) || self.facts.contains_key(name)
    }

    fn reporting_names(&self, theorem: &str) -> Names {
        self.env
            .names()
            .chain(self.facts.keys())
            .map(String::as_str)
            .chain(std::iter::once(theorem))
            .map(str::to_owned)
            .collect()
    }

    fn context(&self, params: &[Param], pos: Pos) -> Result<Locals> {
        let mut locals = Locals::new();
        for param in params {
            if !self.env.is_sort(&param.sort) {
                return Err(pos.error(format!("unknown sort '{}'", param.sort)));
            }
            let name = &param.name;
            if self.known(name) || locals.insert(name.clone(), param.sort.clone()).is_some() {
                return Err(pos.error(format!("parameter '{name}' is already declared")));
            }
        }
        Ok(locals)
    }

    fn formula(&self, e: &Expr, locals: &Locals, pos: Pos) -> Result<Term> {
        let t = self.env.lower(e, locals, pos)?;
        if t.sort() != "Bool" {
            return Err(pos.error(format!(
                "expected a formula of sort Bool, found {}",
                t.sort()
            )));
        }
        Ok(t)
    }

    fn declare(&mut self, d: &Decl) -> Result<Option<Report>> {
        if self.known(&d.name) {
            return Err(d.pos.error(format!("duplicate declaration '{}'", d.name)));
        }
        let fact = match &d.kind {
            DeclKind::Axiom(params, formula) => {
                let locals = self.context(params, d.pos)?;
                let body = self.formula(formula, &locals, d.pos)?;
                Fact {
                    statement: close(params, body, d.pos)?,
                    premises: None,
                }
            }
            DeclKind::Theorem {
                params,
                requires,
                goal,
                proof,
            } => {
                // The current theorem is deliberately absent until its proof checks.
                let checked = replay::check(self, d, params, requires, goal, proof)?;
                let reserved = self.reporting_names(&d.name);
                let (axioms, dependencies) = self.dependencies(&checked.direct, &reserved);
                let report = Report {
                    name: d.name.clone(),
                    statement: checked.statement.display_in(&reserved).to_string(),
                    direct: checked.direct.iter().cloned().collect(),
                    axioms,
                    dependencies,
                    obligations: checked.obligations,
                };
                self.facts.insert(
                    d.name.clone(),
                    Fact {
                        statement: checked.statement,
                        premises: Some(checked.direct),
                    },
                );
                return Ok(Some(report));
            }
            kind => {
                if let DeclKind::Data(ctors) = kind {
                    for c in ctors {
                        if self.facts.contains_key(&c.name) {
                            return Err(d.pos.error(format!("duplicate declaration '{}'", c.name)));
                        }
                    }
                }
                self.env.declare(d)?;
                return Ok(None);
            }
        };
        self.facts.insert(d.name.clone(), fact);
        Ok(None)
    }
}

fn close(params: &[Param], body: Term, pos: Pos) -> Result<Term> {
    body.require_size(params.len(), pos)?;
    Ok(params.iter().rev().fold(body, |t, p| Term::forall(p, t)))
}

/// Check all declarations or the prefix ending with the selected theorem.
/// The caller must still parse the entire document.
pub fn check(declarations: &[Decl], selected: Option<&str>) -> Result<Vec<Report>> {
    let mut theory = Theory::default();
    let mut reports = vec![];
    for d in declarations {
        let report = theory.declare(d).map_err(|mut err| {
            err.message = format!("in '{}': {}", d.name, err.message);
            err
        })?;
        if selected == Some(&d.name) {
            return match report {
                Some(report) => Ok(vec![report]),
                None => Err(d.pos.error(format!("'{}' is not a theorem", d.name))),
            };
        }
        if let Some(report) = report {
            reports.push(report);
        }
    }
    let start = Pos { line: 1, column: 1 };
    if let Some(name) = selected {
        return Err(start.error(format!("unknown theorem '{name}'")));
    }
    if reports.is_empty() {
        return Err(start.error("no theorems to check"));
    }
    Ok(reports)
}

/// A checked prefix and typed target cases, with independent close status.
/// An incomplete proof is reported as open. Invalid scopes, sorts, induction
/// cases or use lines return an error. The target theorem is never assumed.
pub fn close_cases(declarations: &[Decl], selected: &str) -> Result<Vec<CloseCase>> {
    with_target(declarations, selected, replay::collect_cases)
}

fn with_target<T>(
    declarations: &[Decl],
    selected: &str,
    collect: impl FnOnce(&Theory, &Decl) -> Result<Vec<T>>,
) -> Result<Vec<T>> {
    let mut theory = Theory::default();
    for decl in declarations {
        let err_context = |mut err: Error| {
            err.message = format!("in '{}': {}", decl.name, err.message);
            err
        };
        if decl.name == selected {
            if theory.known(&decl.name) {
                return Err(decl
                    .pos
                    .error(format!("duplicate declaration '{}'", decl.name)));
            }
            return collect(&theory, decl).map_err(err_context);
        }
        theory.declare(decl).map_err(err_context)?;
    }
    Err(Pos { line: 1, column: 1 }.error(format!("unknown theorem '{selected}'")))
}
