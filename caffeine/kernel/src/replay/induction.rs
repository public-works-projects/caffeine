//! Structural induction is a top-level rule over a checked finite datatype.
//! Fields are fresh for each case. The only available recursive proofs are
//! specializations of the property at immediate fields of the same datatype.
//! [Stratulat2012] S. Stratulat, A Unified View of Induction Reasoning
//! for First-Order Logic, §2.3, p. 332. R-04a specializes the constructor
//! schema to finite trees and keeps the other parameters fixed.
use super::Context;
use crate::core::{Env, Term};
use crate::syntax::{Applied, Case, Constructor, Expr, Pos, Proof, ProofKind};
use crate::{Names, Result};
use std::borrow::Cow;
use std::collections::BTreeMap;

struct Split<'a, 'p> {
    var: &'p str,
    cases: &'p [Case],
    property: Option<Term>,
    operation: &'static str,
    sort: &'a str,
    constructors: Cow<'a, [Constructor]>,
}

impl Context<'_> {
    pub(super) fn induction_cases(
        &self,
        proof: &Proof,
        goal: &Term,
        log: &mut Vec<String>,
        mut visit: impl FnMut(&Self, &Case, &Term, &mut Vec<String>) -> Result<()>,
    ) -> Result<()> {
        let Split {
            var,
            cases,
            property,
            operation,
            sort,
            constructors,
        } = self.split(proof, goal)?;
        match &property {
            Some(property) => log.push(format!("induction property on {var} : {property}")),
            None => log.push(format!("match {var}")),
        }
        let mut seen = Names::new();
        for case in cases {
            let label = &case.constructor;
            let ctor = constructors
                .iter()
                .find(|c| Applied::owner(&c.name) == label)
                .ok_or_else(|| {
                    case.pos
                        .error(format!("'{label}' is not a constructor of {sort}"))
                })?;
            if !seen.insert(label.clone()) {
                return Err(case.pos.error(format!("duplicate case '{label}'")));
            }
            let mut branch = vec![];
            let result = self
                .case_context(case, ctor, var, goal, property.as_ref(), &mut branch)
                .and_then(|(cx, case_goal)| visit(&cx, case, &case_goal, &mut branch));
            result.map_err(|mut e| {
                e.message = format!("case {label}: {}\n  {}", e.message, branch.join("\n  "));
                e
            })?;
            log.push(format!(
                "case {label} ({}) at {}:{}",
                case.fields.join(", "),
                case.pos.line,
                case.pos.column
            ));
            log.extend(branch.into_iter().map(|line| format!("  {line}")));
        }
        for ctor in constructors.iter() {
            let label = Applied::owner(&ctor.name);
            if !seen.contains(label) {
                return Err(proof
                    .pos
                    .error(format!("missing case '{label}' in {operation} on {var}")));
            }
        }
        Ok(())
    }

    fn split<'p>(&self, proof: &'p Proof, goal: &Term) -> Result<Split<'_, 'p>> {
        let (var, cases, property) = match &proof.kind {
            ProofKind::Induction { var, cases, .. } => {
                (var, cases, Some(self.induction_property(var, goal)))
            }
            ProofKind::Match { var, cases, .. } => (var, cases, None),
            _ => return Err(proof.pos.error("expected match or induction")),
        };
        let operation = if property.is_some() {
            "induction"
        } else {
            "match"
        };
        let (sort, constructors) = self.split_datatype(var, proof.pos, operation)?;
        Ok(Split {
            var,
            cases,
            property,
            operation,
            sort,
            constructors,
        })
    }

    // Inspect one arm without replaying siblings. Only induction_cases
    // checks exhaustiveness and can contribute to a checked proof.
    pub(super) fn arm_at<'p>(
        &self,
        proof: &'p Proof,
        goal: &Term,
        index: usize,
    ) -> Result<(Self, &'p Case, Term)> {
        let split = self.split(proof, goal)?;
        let case = split
            .cases
            .get(index)
            .ok_or_else(|| proof.pos.error("invalid arm index"))?;
        let ctor = split
            .constructors
            .iter()
            .find(|c| Applied::owner(&c.name) == case.constructor)
            .ok_or_else(|| {
                case.pos.error(format!(
                    "'{}' is not a constructor of {}",
                    case.constructor, split.sort
                ))
            })?;
        let (cx, target) = self.case_context(
            case,
            ctor,
            split.var,
            goal,
            split.property.as_ref(),
            &mut vec![],
        )?;
        Ok((cx, case, target))
    }

    fn split_datatype(
        &self,
        var: &str,
        pos: Pos,
        operation: &str,
    ) -> Result<(&str, Cow<'_, [Constructor]>)> {
        let sort = self
            .locals
            .get(var)
            .ok_or_else(|| pos.error(format!("unknown {operation} parameter '{var}'")))?;
        let constructors = self.theory.env.constructors(sort).ok_or_else(|| {
            pos.error(format!(
                "{operation} requires a finite-tree datatype, '{sort}' has no checked constructors"
            ))
        })?;
        Ok((sort, constructors))
    }

    fn induction_property(&self, var: &str, goal: &Term) -> Term {
        // [NipkowPaulsonWenzelTutorial] Isabelle/HOL: A Proof Assistant
        // for Higher-Order Logic, §9.2.1, pp. 178–179. R-04a IND-CTX
        // turns each dependent premise into an implication before
        // substituting a child. Independent premises stay in context.
        self.premise_order
            .iter()
            .rev()
            .map(|name| &self.proofs[name])
            .filter(|premise| premise.contains_local(var))
            .fold(goal.clone(), |property, premise| {
                Term::imp(premise.clone(), property)
            })
    }

    fn case_context(
        &self,
        case: &Case,
        ctor: &Constructor,
        var: &str,
        goal: &Term,
        property: Option<&Term>,
        log: &mut Vec<String>,
    ) -> Result<(Self, Term)> {
        let sort = &self.locals[var];
        let pos = case.pos;
        if case.fields.len() != ctor.fields.len() {
            return Err(pos.error(format!(
                "expected {} fields, found {}",
                ctor.fields.len(),
                case.fields.len()
            )));
        }
        let mut cx = self.clone();
        let mut args = vec![];
        let mut children = vec![];
        let mut case_fields = vec![];
        for (field, ty) in case.fields.iter().zip(&ctor.fields) {
            if Env::reserved_numeric_name(field) {
                return Err(pos.error(format!("reserved case field name `{field}`")));
            }
            cx.fresh(field, pos)?;
            cx.locals.insert(field.clone(), ty.clone());
            let arg = Expr::Name(field.clone());
            let is_child = property.is_some() && ty == sort;
            let is_measured = cx.group.is_some() && self.theory.env.is_datatype(ty);
            if is_child || is_measured {
                let field = self.theory.env.lower(&arg, &cx.locals, pos)?;
                if is_child {
                    children.push(field.clone());
                }
                if is_measured {
                    case_fields.push(field);
                }
            }
            args.push(arg);
        }
        cx.locals.remove(var);
        // R-SORT-02. Branch labels are local to a split. Its constructor
        // and fields retain the full applied rank, including at a leaf.
        if ctor.name.contains('[') {
            cx.arm_heads.insert(ctor.name.clone());
        }
        let pattern = Expr::App(ctor.name.clone(), args);
        let instance = self.theory.env.lower(&pattern, &cx.locals, pos)?;
        if let Some(group) = &mut cx.group {
            group.case(var, &case.constructor, instance.clone(), case_fields);
        }
        let replace = BTreeMap::from([(var.to_string(), instance)]);
        let case_goal = goal.subst(&replace);
        case_goal.require_size(0, pos)?;
        for (name, h) in &mut cx.proofs {
            *h = h.subst(&replace);
            h.require_size(0, pos)?;
            log.push(format!("assume {name} : {h}"));
        }
        cx.case_hypotheses(case, var, property, children, log)?;
        log.push(format!("goal {case_goal}"));
        Ok((cx, case_goal))
    }

    fn case_hypotheses(
        &mut self,
        case: &Case,
        var: &str,
        property: Option<&Term>,
        children: Vec<Term>,
        log: &mut Vec<String>,
    ) -> Result<()> {
        let pos = case.pos;
        if children.len() != case.hypotheses.len() {
            return Err(pos.error(format!(
                "expected {} induction hypotheses for the recursive children, found {}",
                children.len(),
                case.hypotheses.len()
            )));
        }
        for (child, name) in children.into_iter().zip(&case.hypotheses) {
            self.fresh(name, pos)?;
            if let Some(group) = &self.group {
                group.induction_child(&child, pos)?;
            }
            let ih = property
                .expect("induction property for recursive children")
                .subst(&BTreeMap::from([(var.to_string(), child.clone())]));
            ih.require_size(0, pos)?;
            log.push(format!("{name} for child {child} : {ih}"));
            self.proofs.insert(name.clone(), ih);
        }
        Ok(())
    }
}
