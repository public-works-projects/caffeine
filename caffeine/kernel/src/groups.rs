//! R-06 PROOF-GROUP. Check all conditional proofs before publishing any
//! statement. Each recursive instance has a strictly smaller tagged measure.
mod measure;
use crate::core::{Env, Locals, Term};
use crate::replay::{self, Checked};
use crate::syntax::{Decl, DeclKind, Expr, Param, Pos, ProofKind};
use crate::termination::Relation;
use crate::{CheckResult, CloseCase, Names, Result, Theory};
use measure::{Plan, Residual};
use std::cell::RefCell;
use std::collections::BTreeMap;

/// Typed structural comparison for an application inside a proof component.
/// Rows are callee parameters and columns are caller parameters.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallRow {
    pub caller: String,
    pub callee: String,
    pub case: Option<String>,
    pub pos: Pos,
    pub relations: Vec<Vec<Relation>>,
    pub implicit: bool,
}

pub(super) struct Group<'a> {
    members: BTreeMap<&'a str, Member<'a>>,
    trace: Option<RefCell<Vec<CallRow>>>,
}

struct Member<'a> {
    params: &'a [Param],
    statement: Term,
    measure: Option<Plan>,
}

#[derive(Clone)]
pub(super) struct Scope<'a> {
    group: &'a Group<'a>,
    env: &'a Env,
    caller: &'a str,
    parameters: Vec<Term>,
    pattern: Option<Pattern>,
    branch: Option<String>,
}

#[derive(Clone)]
struct Pattern {
    index: usize,
    name: String,
    children: Vec<Term>,
}

// A declaration with no recursive edges still has to typecheck its annotation.
pub(super) fn validate_annotation(theory: &Theory, decl: &Decl, params: &[Param]) -> Result<()> {
    if let DeclKind::Theorem { proof, .. } = &decl.kind
        && matches!(proof.kind, ProofKind::Measured { .. })
    {
        Plan::check(theory, decl, params)?;
    }
    Ok(())
}

pub(super) fn check(theory: &Theory, members: &[&Decl]) -> CheckResult<Vec<Checked>> {
    Group::new(theory, members, false)?.check_all(theory, members)
}

pub(super) fn inspect(
    theory: &Theory,
    members: &[&Decl],
    selected: &Decl,
) -> Result<Vec<CloseCase>> {
    let group = Group::new(theory, members, false)?;
    let mut cases = replay::collect_group_cases(theory, selected, &group)?;
    if let Err(failure) = group.check_all(theory, members) {
        let reason = &failure.error().message;
        for case in &mut cases {
            case.open
                .get_or_insert_with(|| format!("proof group: {reason}"));
        }
    }
    Ok(cases)
}

pub(super) fn rows(theory: &Theory, members: &[&Decl]) -> Result<Vec<CallRow>> {
    let group = Group::new(theory, members, true)?;
    for member in members {
        replay::trace_group_cases(theory, member, &group)?;
    }
    Ok(group.trace.expect("trace mode").into_inner())
}

impl<'a> Group<'a> {
    pub(super) fn new(theory: &Theory, declarations: &[&'a Decl], advisory: bool) -> Result<Self> {
        let mut members = BTreeMap::new();
        for d in declarations {
            if theory.known(&d.name) {
                return Err(d.pos.error(format!("duplicate declaration '{}'", d.name)));
            }
            let DeclKind::Theorem {
                params,
                requires,
                goal,
                proof,
            } = &d.kind
            else {
                return Err(d.pos.error("expected a proof group member"));
            };
            if matches!(proof.body().kind, ProofKind::Todo) {
                return Err(proof
                    .pos
                    .error("pending statements cannot be recursive proofs"));
            }
            let measure = if advisory {
                None
            } else {
                Some(Plan::check(theory, d, params)?)
            };
            let statement = replay::assumption(theory, d, params, requires, goal)?;
            let member = Member {
                params,
                statement,
                measure,
            };
            if members.insert(d.name.as_str(), member).is_some() {
                return Err(d.pos.error(format!("duplicate declaration '{}'", d.name)));
            }
        }
        for d in declarations {
            let DeclKind::Theorem {
                params, requires, ..
            } = &d.kind
            else {
                unreachable!()
            };
            for name in params
                .iter()
                .map(|p| &p.name)
                .chain(requires.iter().map(|(n, _)| n))
            {
                if members.contains_key(name.as_str()) {
                    return Err(d
                        .pos
                        .error(format!("'{name}' shadows a proof group member")));
                }
            }
        }
        measure::check_shapes(&members, declarations)?;
        let trace = advisory.then(|| RefCell::new(Vec::new()));
        Ok(Self { members, trace })
    }

    fn check_all(&self, theory: &Theory, declarations: &[&Decl]) -> CheckResult<Vec<Checked>> {
        let mut checked = Vec::new();
        let mut dependencies = Names::new();
        for d in declarations {
            let proof =
                replay::check_in_group(theory, d, self).map_err(|e| e.in_declaration(&d.name))?;
            dependencies.extend(proof.direct.iter().cloned());
            checked.push(proof);
        }
        for proof in &mut checked {
            proof.direct = dependencies.clone();
        }
        Ok(checked)
    }

    pub(super) fn scope(
        &'a self,
        theory: &'a Theory,
        caller: &'a str,
        locals: &Locals,
    ) -> Result<Scope<'a>> {
        let parameters = self.members[caller]
            .params
            .iter()
            .map(|p| {
                theory
                    .env
                    .lower(&Expr::Name(p.name.clone()), locals, Pos::default())
            })
            .collect::<Result<Vec<_>>>()?;
        Ok(Scope {
            group: self,
            env: &theory.env,
            caller,
            parameters,
            pattern: None,
            branch: None,
        })
    }
}

impl Scope<'_> {
    pub(super) fn names(&self) -> impl Iterator<Item = &str> {
        self.group.members.keys().copied()
    }

    pub(super) fn statement(&self, name: &str) -> Option<&Term> {
        self.group.members.get(name).map(|member| &member.statement)
    }

    pub(super) fn advisory(&self) -> bool {
        self.group.trace.is_some()
    }

    pub(super) fn guard(&mut self, name: &str) {
        self.branch = Some(name.into());
    }

    pub(super) fn case(&mut self, var: &str, name: &str, instance: Term, children: Vec<Term>) {
        let index = self.group.members[self.caller]
            .params
            .iter()
            .position(|p| p.name == var)
            .expect("case scrutinee is a parameter");
        self.parameters[index] = instance;
        self.pattern = Some(Pattern {
            index,
            name: name.to_owned(),
            children,
        });
    }

    pub(super) fn induction_child(&self, child: &Term, pos: Pos) -> Result<()> {
        let mut arguments = self.parameters.clone();
        arguments[self.pattern.as_ref().expect("induction case").index] = child.clone();
        if self
            .application(self.caller, &arguments, pos, true)?
            .is_some()
        {
            return Err(pos.error("an implicit induction hypothesis needs structural descent"));
        }
        Ok(())
    }

    pub(super) fn application(
        &self,
        target: &str,
        arguments: &[Term],
        pos: Pos,
        implicit: bool,
    ) -> Result<Option<Term>> {
        let callee = &self.group.members[target];
        let Some(arguments) = arguments.get(..callee.params.len()) else {
            return Err(pos.error(format!(
                "application to '{target}' is missing statement parameters"
            )));
        };
        let relations = arguments
            .iter()
            .map(|actual| {
                self.parameters
                    .iter()
                    .enumerate()
                    .map(|(i, caller)| self.relation(actual, caller, i))
                    .collect()
            })
            .collect::<Vec<_>>();
        if let Some(trace) = &self.group.trace {
            trace.borrow_mut().push(CallRow {
                caller: self.caller.to_owned(),
                callee: target.to_owned(),
                case: self
                    .pattern
                    .as_ref()
                    .map(|p| p.name.clone())
                    .or_else(|| self.branch.clone()),
                pos,
                relations,
                implicit,
            });
            return Ok(None);
        }
        let caller = &self.group.members[self.caller];
        let before = caller.endpoint(&self.parameters);
        let after = callee.endpoint(arguments);
        match before.decrease(&after, self.env, &relations, pos)? {
            Residual::Solved => Ok(None),
            Residual::Claim(term) => Ok(Some(term)),
            Residual::Failed => {
                let step = if implicit {
                    "induction hypothesis"
                } else {
                    "recursive use"
                };
                Err(pos.error(format!(
                    "{step} from '{}' to '{target}' does not decrease its measure",
                    self.caller
                )))
            }
        }
    }

    fn relation(&self, actual: &Term, caller: &Term, index: usize) -> Relation {
        if actual == caller {
            return Relation::Same;
        }
        if self
            .pattern
            .as_ref()
            .is_some_and(|p| p.index == index && p.children.contains(actual))
        {
            Relation::Smaller
        } else {
            Relation::Unknown
        }
    }
}

#[cfg(test)]
mod tests;
