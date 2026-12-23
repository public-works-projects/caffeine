use super::{DeclKind, Expr, Obligation, Origin, Param, Prepared, Query, Write, binders, patterns};
use crate::parser::Document;
use caffeine_kernel::syntax::Pos;

// The checker has already admitted the equation. Derive a pattern only
// from its checked application, never from a similarly named function.
fn equation<'a>(expr: &'a Expr, name: &str) -> (Vec<Param>, Prepared<'a>) {
    let mut body = expr;
    let mut vars = Vec::new();
    while let Expr::Forall(p, e) = body {
        vars.push(p.clone());
        body = e;
    }
    let head = match body {
        Expr::Eq(lhs, _) => lhs,
        Expr::Imp(_, rhs) if name.ends_with("_backward") => rhs,
        Expr::Imp(lhs, _) => lhs,
        _ => return (vec![], Prepared::default()),
    };
    // A forward projection of a quantified predicate has extra arguments.
    // Scope the pattern to just the defining function's arguments.
    let mut count = 0;
    while count < vars.len() && mentions(head, &vars[count].name) {
        count += 1;
    }
    let groups = if count > 0 {
        vec![vec![(**head).clone()]]
    } else {
        vec![]
    };
    vars.truncate(count);
    (
        vars,
        Prepared {
            groups,
            binders: &[],
        },
    )
}

fn mentions(term: &Expr, name: &str) -> bool {
    match term {
        Expr::Name(n) => n == name,
        Expr::App(_, args) => args.iter().any(|a| mentions(a, name)),
        _ => false,
    }
}

impl Query {
    pub(super) fn checked_compare(&mut self, label: &str, expr: &Expr) -> Result<(), String> {
        let (vars, mut groups) = equation(expr, label);
        groups.binders = &vars;
        let origin = format!("Checked definition · {label}");
        let shown = self.assertion(origin, label, &vars, &groups, expr, None)?;
        // Authored source re-enters through the prelude. An anonymous view
        // carries its own native assertion, including the trigger and QID.
        if !self.source_document {
            writeln!(self.display, "    {shown}").unwrap();
        }
        Ok(())
    }

    pub(super) fn offered(
        &mut self,
        doc: &Document,
        goal: &Obligation,
        offers: &[(Pos, &str, &str)],
    ) -> Result<(), String> {
        for &(pos, name, id) in offers {
            let expr = &goal.globals[id];
            let origin = format!("allow {name} at line {} · {id}", pos.line);
            if goal.definitions.values().flatten().any(|n| n == id) {
                if doc.triggers.contains_key(id) {
                    let groups = patterns(doc, id, expr, goal, None, &self.schemes)?;
                    self.assert(origin, id, groups.binders, &groups, expr)?;
                    continue;
                }
                let (vars, mut groups) = equation(expr, id);
                groups.binders = &vars;
                self.assert(origin, id, &vars, &groups, expr)?;
                continue;
            }
            let decl = doc
                .decls
                .iter()
                .find(|d| d.name == id)
                .ok_or("Missing allowed spec")?;
            if !decl.sort_params.is_empty() {
                continue;
            }
            let source = spec_binders(decl, expr)?;
            let groups = patterns(doc, id, expr, goal, None, &self.schemes)?;
            self.assert(origin, id, &source, &groups, expr)?;
        }
        Ok(())
    }

    pub(super) fn instances(&mut self, doc: &Document, goal: &Obligation) -> Result<(), String> {
        let calls = std::mem::take(&mut self.plan.calls);
        for call in &calls {
            let kind = if self.plan.numeric {
                "Numeric"
            } else {
                "Structural"
            };
            for fact in &call.facts {
                self.assert(
                    format!("{kind} candidate · {}", call.line),
                    "",
                    &[],
                    &Prepared::default(),
                    fact,
                )?;
            }
        }
        self.plan.calls = calls;
        for (pos, name, facts) in &goal.instances {
            let span = doc.use_span(*pos);
            for fact in facts {
                self.assert(
                    Origin {
                        label: format!("use {name} at line {}", pos.line),
                        span: span.clone(),
                    },
                    "",
                    &[],
                    &Prepared::default(),
                    fact,
                )?;
            }
        }
        Ok(())
    }
}

pub(super) fn spec_binders(decl: &super::Decl, expr: &Expr) -> Result<Vec<Param>, String> {
    let (params, body) = match &decl.kind {
        DeclKind::Axiom(params, body) => (params, binders(body)),
        DeclKind::Theorem {
            params,
            requires,
            goal,
            ..
        } => (
            params,
            requires
                .iter()
                .map(|(_, expr)| expr)
                .chain([goal])
                .flat_map(binders)
                .collect(),
        ),
        _ => return Err(format!("'{}' is not a spec", decl.name)),
    };
    let source = params.iter().cloned().chain(body).collect();
    Ok(super::align_binders(source, expr))
}
