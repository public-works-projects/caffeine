//! Independent checking of a closed, ordered sequence of Caffeine declarations.
#![forbid(unsafe_code)]

mod admission;
mod components;
mod core;
mod declaration_groups;
mod diagnostics;
mod obligation;
mod replay;
pub mod syntax;
pub mod termination;

pub use components::components;
pub(crate) use declaration_groups::declaration_groups;
pub use diagnostics::{CheckFailure, GroundAssignment, GroundValue, OpenGoal};
pub use obligation::{CloseCase, Obligation};

use crate::core::{Env, Locals, Term};
use crate::syntax::{Decl, Error, Expr, Param, Pos};
use std::collections::{BTreeMap, BTreeSet};

type Result<T> = std::result::Result<T, Error>;
type CheckResult<T> = std::result::Result<T, CheckFailure>;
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

struct Fact {
    statement: Term,
    // None marks an axiom. A theorem may have an empty set of premises.
    premises: Option<Names>,
}

#[derive(Default)]
struct Theory {
    env: Env,
    facts: BTreeMap<String, Fact>,
    definitions: BTreeMap<String, Vec<String>>,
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
}

fn close(params: &[Param], body: Term, pos: Pos) -> Result<Term> {
    body.require_size(params.len(), pos)?;
    Ok(params.iter().rev().fold(body, |t, p| Term::forall(p, t)))
}

/// Check all declarations or the prefix ending with the selected theorem.
/// The caller must still parse the entire document.
pub fn check(declarations: &[Decl], selected: Option<&str>) -> Result<Vec<Report>> {
    check_detailed(declarations, selected).map_err(CheckFailure::into_error)
}

/// Check the same prefix as [`check`], with structured failure information.
pub fn check_detailed(declarations: &[Decl], selected: Option<&str>) -> CheckResult<Vec<Report>> {
    let mut theory = Theory::default();
    let mut reports = vec![];
    for group in declaration_groups(declarations) {
        let report = theory
            .declare_group(group)
            .map_err(|failure| failure.in_declaration(&group[0].name))?;
        if let Some(d) = group.iter().find(|decl| selected == Some(&decl.name)) {
            return match report {
                Some(report) => Ok(vec![report]),
                None => Err(d.pos.error(format!("'{}' is not a theorem", d.name)).into()),
            };
        }
        if let Some(report) = report {
            reports.push(report);
        }
    }
    let start = Pos { line: 1, column: 1 };
    if let Some(name) = selected {
        return Err(start.error(format!("unknown theorem '{name}'")).into());
    }
    if reports.is_empty() && !theory.facts.values().any(|fact| fact.premises.is_none()) {
        return Err(start.error("no theorems to check").into());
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
    for group in declaration_groups(declarations) {
        if let Some(decl) = group.iter().find(|decl| decl.name == selected) {
            if theory.known(&decl.name) {
                return Err(decl
                    .pos
                    .error(format!("duplicate declaration '{}'", decl.name)));
            }
            return collect(&theory, decl).map_err(|error| {
                CheckFailure::from(error)
                    .in_declaration(&decl.name)
                    .into_error()
            });
        }
        theory
            .declare_group(group)
            .map_err(|failure| failure.in_declaration(&group[0].name).into_error())?;
    }
    Err(Pos { line: 1, column: 1 }.error(format!("unknown theorem '{selected}'")))
}
