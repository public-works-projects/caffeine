//! R-06 PROOF-GROUP. Check all conditional proofs before publishing any
//! statement. Each recursive instance has a strictly smaller tagged measure.
use crate::core::{Locals, Term};
use crate::replay::{self, Checked};
use crate::syntax::{Decl, DeclKind, Expr, Measure, Param, Pos, ProofKind};
use crate::termination::{Relation, decreases};
use crate::{CheckResult, CloseCase, Names, Result, Theory};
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
    measure: Option<Measure>,
}

#[derive(Clone)]
pub(super) struct Scope<'a> {
    group: &'a Group<'a>,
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
                Some(measure(theory, d, params)?)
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
        theory: &Theory,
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
            caller,
            parameters,
            pattern: None,
            branch: None,
        })
    }
}

fn measure(theory: &Theory, d: &Decl, params: &[Param]) -> Result<Measure> {
    let DeclKind::Theorem { proof, .. } = &d.kind else {
        unreachable!()
    };
    let measure = match &proof.kind {
        ProofKind::Measured { measure, .. } => measure.clone(),
        ProofKind::Induction { var, .. } => {
            let index = params.iter().position(|p| &p.name == var).ok_or_else(|| {
                proof
                    .pos
                    .error(format!("unknown induction parameter '{var}'"))
            })?;
            Measure::single(index)
        }
        _ => {
            return Err(proof.pos.error(format!(
                "recursive proof '{}' is in a cycle and needs a decrease certificate",
                d.name
            )));
        }
    };
    if measure
        .levels
        .iter()
        .any(|level| level.indices().is_empty())
        || measure.indices().into_iter().any(|i| {
            params
                .get(i)
                .is_none_or(|p| theory.env.constructors(&p.sort).is_none())
        })
    {
        return Err(proof
            .pos
            .error("measure positions must select finite-tree datatype parameters"));
    }
    Ok(measure)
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
        self.application(self.caller, &arguments, pos, true)
    }

    pub(super) fn application(
        &self,
        target: &str,
        arguments: &[Term],
        pos: Pos,
        implicit: bool,
    ) -> Result<()> {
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
            return Ok(());
        }
        let caller_measure = self.group.members[self.caller]
            .measure
            .as_ref()
            .expect("checked measure");
        let callee_measure = callee.measure.as_ref().expect("checked measure");
        if decreases(caller_measure, callee_measure, &relations) {
            Ok(())
        } else {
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
