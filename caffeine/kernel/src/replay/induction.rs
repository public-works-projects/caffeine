//! Structural induction is a top-level rule over a checked finite datatype.
//! Fields are fresh for each case. The only available recursive proofs are
//! specializations of the property at immediate fields of the same datatype.
use super::{Context, Evidence};
use crate::core::Term;
use crate::syntax::{Case, Constructor, Expr, Pos, Proof, ProofKind};
use crate::{Names, Result};
use std::collections::BTreeMap;

impl Context<'_> {
    pub(super) fn induction_cases(
        &self,
        proof: &Proof,
        goal: &Term,
        log: &mut Vec<String>,
        mut visit: impl FnMut(&Self, &Case, &Term, &mut Vec<String>) -> Result<()>,
    ) -> Result<()> {
        let ProofKind::Induction {
            var,
            generalizing,
            cases,
        } = &proof.kind
        else {
            return Err(proof.pos.error("expected a structural induction proof"));
        };
        let pos = proof.pos;
        let (sort, constructors) = self.induction_datatype(var, pos)?;
        let property = self.induction_property(var, generalizing, goal, pos)?;
        log.push(format!("induction property on {var} : {property}"));
        let mut seen = Names::new();
        for case in cases {
            let label = &case.constructor;
            let ctor = constructors
                .iter()
                .find(|c| &c.name == label)
                .ok_or_else(|| {
                    case.pos
                        .error(format!("'{label}' is not a constructor of {sort}"))
                })?;
            if !seen.insert(label.clone()) {
                return Err(case.pos.error(format!("duplicate case '{label}'")));
            }
            let mut branch = vec![];
            let result = self
                .case_context(case, ctor, var, goal, &property, &mut branch)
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
        for ctor in constructors {
            if !seen.contains(&ctor.name) {
                return Err(pos.error(format!(
                    "missing case '{}' in induction on {var}",
                    ctor.name
                )));
            }
        }
        Ok(())
    }

    fn induction_datatype(&self, var: &str, pos: Pos) -> Result<(&str, &[Constructor])> {
        let sort = self
            .locals
            .get(var)
            .ok_or_else(|| pos.error(format!("unknown induction parameter '{var}'")))?;
        let constructors = self.theory.env.constructors(sort).ok_or_else(|| {
            pos.error(format!(
                "induction requires a finite-tree datatype, '{sort}' has no checked constructors"
            ))
        })?;
        Ok((sort, constructors))
    }

    fn induction_property(
        &self,
        var: &str,
        generalizing: &[String],
        goal: &Term,
        pos: Pos,
    ) -> Result<Term> {
        // Any premise mentioning the scrutinee must become part of the
        // induction property. Otherwise the IH could silently assume the
        // parent's premise when used at a child.
        let mut generalized = Names::new();
        let mut property = goal.clone();
        for name in generalizing.iter().rev() {
            let h = self
                .proofs
                .get(name)
                .ok_or_else(|| pos.error(format!("unknown premise '{name}'")))?;
            if !generalized.insert(name.clone()) {
                return Err(pos.error(format!("duplicate generalized premise '{name}'")));
            }
            property = Term::imp(h.formula.clone(), property);
        }
        for (name, h) in &self.proofs {
            if h.formula.contains_local(var) && !generalized.contains(name) {
                return Err(pos.error(format!(
                    "premise '{name}' depends on '{var}', include it in 'generalizing'"
                )));
            }
        }
        Ok(property)
    }

    fn case_context(
        &self,
        case: &Case,
        ctor: &Constructor,
        var: &str,
        goal: &Term,
        property: &Term,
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
        for (field, ty) in case.fields.iter().zip(&ctor.fields) {
            cx.fresh(field, pos)?;
            cx.locals.insert(field.clone(), ty.clone());
            let arg = Expr::Name(field.clone());
            if ty == sort {
                children.push(self.theory.env.lower(&arg, &cx.locals, pos)?);
            }
            args.push(arg);
        }
        cx.locals.remove(var);
        let pattern = Expr::App(ctor.name.clone(), args);
        let instance = self.theory.env.lower(&pattern, &cx.locals, pos)?;
        let replace = BTreeMap::from([(var.to_string(), instance)]);
        let case_goal = goal.subst(&replace);
        for (name, h) in &mut cx.proofs {
            h.formula = h.formula.subst(&replace);
            log.push(format!("assume {name} : {}", h.formula));
        }
        if children.len() != case.hypotheses.len() {
            return Err(pos.error(format!(
                "expected {} induction hypotheses for the recursive children, found {}",
                children.len(),
                case.hypotheses.len()
            )));
        }
        for (child, name) in children.into_iter().zip(&case.hypotheses) {
            cx.fresh(name, pos)?;
            let ih = property.subst(&BTreeMap::from([(var.to_string(), child.clone())]));
            log.push(format!("{name} for child {child} : {ih}"));
            cx.proofs.insert(name.clone(), Evidence::local(ih));
        }
        log.push(format!("goal {case_goal}"));
        Ok((cx, case_goal))
    }
}
