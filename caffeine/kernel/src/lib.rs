//! Independent checking of a closed, ordered sequence of Caffeine declarations.
#![forbid(unsafe_code)]

mod admission;
mod checking;
mod components;
mod core;
mod declaration_groups;
mod diagnostics;
mod groups;
mod obligation;
mod replay;
pub mod syntax;
pub mod termination;

pub use checking::{
    check, check_detailed, close_cases, proof_scope, termination_rows, validate_statements,
};
pub use components::components;
pub(crate) use declaration_groups::declaration_groups;
pub use diagnostics::{CheckFailure, GroundAssignment, GroundValue, OpenArm, OpenGoal};
pub use groups::CallRow;
pub use obligation::{CloseCase, FactOrigin, Obligation, ProgramPoint, ProofScope, VisibleFact};

use crate::core::{Env, Locals, Term};
use crate::syntax::{Error, Expr, Param, Pos};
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
    sort_params: Vec<String>,
    statement: Term,
    // None marks an axiom. A theorem may have an empty set of premises.
    premises: Option<Names>,
}

#[derive(Default)]
struct Theory {
    ordering: bool,
    env: Env,
    facts: BTreeMap<String, Fact>,
    definitions: BTreeMap<String, Vec<String>>,
}

fn statement_text(statement: &Term, params: &[String], reserved: &Names) -> String {
    if params.is_empty() {
        return statement.display_in(reserved).to_string();
    }
    let mut names = reserved.clone();
    names.extend(params.iter().cloned());
    format!("[{}] {}", params.join(", "), statement.display_in(&names))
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
                        statement_text(&fact.statement, &fact.sort_params, reserved)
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
            if name.contains(['[', ']', ','])
                || self.known(name)
                || locals.insert(name.clone(), param.sort.clone()).is_some()
            {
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
