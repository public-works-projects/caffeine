mod ranks;
#[cfg(test)]
mod tests;

use super::encode::{Formula, binders, symbol};
use super::pattern::{self, Prepared};
use caffeine_discovery::snapshot;
use caffeine_front::parser::Document;
use caffeine_kernel::{
    Obligation,
    syntax::{Case, Decl, DeclKind, Expr, Param, ProofKind},
};
use std::collections::BTreeSet;
use std::fmt::Write;

#[derive(Default)]
pub struct Query {
    pub order: super::hints::Order,
    pub script: String,
    pub display: String,
    pub aliases: Vec<String>,
    pub origins: Vec<String>,
    pub warnings: Vec<String>,
    definitions: BTreeSet<String>,
    uses_definition: bool,
    reserved: BTreeSet<String>,
}

struct CaseScope<'a> {
    order: Vec<&'a str>,
    labels: Vec<&'a String>,
    arm: Option<(&'a str, &'a Case)>,
}

impl<'a> CaseScope<'a> {
    fn read(
        goal: &Obligation,
        params: &'a [Param],
        requires: &'a [(String, Expr)],
        proof: &'a ProofKind,
    ) -> Self {
        let mut case_scope = Self {
            order: params.iter().map(|p| p.name.as_str()).collect(),
            labels: requires.iter().map(|(n, _)| n).collect(),
            arm: None,
        };
        if let ProofKind::Induction { var, cases, .. } = proof
            && let Some(case) = cases
                .iter()
                .find(|c| Some(&c.constructor) == goal.case.as_ref())
        {
            case_scope.arm = Some((var, case));
            case_scope
                .order
                .extend(case.fields.iter().map(String::as_str));
            case_scope.labels.extend(&case.hypotheses);
        }
        case_scope
    }
}

impl Query {
    pub fn unavailable(error: String) -> Self {
        Self {
            warnings: vec![error],
            ..Self::default()
        }
    }
    fn assert(
        &mut self,
        origin: String,
        name: &str,
        src: &[Param],
        patterns: &Prepared<'_>,
        expr: &Expr,
    ) {
        let mut sender = Formula::new(&self.reserved, &self.definitions, name, src, patterns);
        let (formula, display) = sender.encode(expr);
        if !name.is_empty() {
            self.order.insert(name.into(), sender.order);
        }
        self.aliases.extend(
            sender
                .aliases
                .into_iter()
                .map(|alias| format!("{origin} · {alias}")),
        );
        self.uses_definition |= sender.uses_definition;
        self.origins.push(origin);
        writeln!(self.script, "(assert {formula})").unwrap();
        writeln!(self.display, "    {display}").unwrap();
    }

    fn hypotheses(
        &mut self,
        doc: &Document,
        goal: &Obligation,
        prefix: &[Decl],
        requires: &[(String, Expr)],
        scope: CaseScope<'_>,
    ) -> Result<(), String> {
        let mut seen = BTreeSet::new();
        for n in scope.labels.into_iter().chain(goal.hypotheses.keys()) {
            if let Some(expr) = goal.hypotheses.get(n)
                && seen.insert(n)
            {
                let source = hypothesis_binders(requires, prefix, n, expr);
                let key = format!("{}/{n}", goal.theorem);
                let label = if n.starts_with('$') { "" } else { n };
                let origin = if label.is_empty() {
                    "Unlabelled premise".into()
                } else if scope.arm.is_some_and(|(_, arm)| arm.hypotheses.contains(n)) {
                    format!("Induction hypothesis {n}")
                } else {
                    format!("Premise {n}")
                };
                let groups = patterns(doc, &key, expr, goal, scope.arm)?;
                self.assert(origin, label, &source, &groups, expr);
            }
        }
        Ok(())
    }

    fn globals(
        &mut self,
        doc: &Document,
        goal: &Obligation,
        prefix: &[Decl],
    ) -> Result<(), String> {
        for d in prefix {
            if let Some(expr) = goal.globals.get(&d.name) {
                let (kind, params, body) = match &d.kind {
                    DeclKind::Axiom(params, body) => ("Axiom", params, binders(&[], body)),
                    DeclKind::Theorem {
                        params,
                        requires,
                        goal,
                        ..
                    } => {
                        let body = requires
                            .iter()
                            .map(|(_, expr)| expr)
                            .chain([goal])
                            .flat_map(|expr| binders(&[], expr))
                            .collect();
                        ("Theorem", params, body)
                    }
                    _ => continue,
                };
                let src = params.iter().cloned().chain(body).collect();
                let src = align_binders(src, expr);
                let groups = patterns(doc, &d.name, expr, goal, None)?;
                self.assert(format!("{kind} {}", d.name), &d.name, &src, &groups, expr);
            }
        }
        Ok(())
    }
}

fn hypothesis_binders(
    requires: &[(String, Expr)],
    prefix: &[Decl],
    name: &str,
    expr: &Expr,
) -> Vec<Param> {
    let source = requires
        .iter()
        .find(|(key, _)| key == name)
        .map(|(_, expr)| binders(prefix, expr))
        .unwrap_or_else(|| {
            requires
                .iter()
                .flat_map(|(_, expr)| binders(prefix, expr))
                .collect()
        });
    // A normalized substitution can introduce or duplicate binders. In a
    // different-length sequence the source position is not a naming hint.
    align_binders(source, expr)
}

fn align_binders(source: Vec<Param>, expr: &Expr) -> Vec<Param> {
    if source.len() == binders(&[], expr).len() {
        source
    } else {
        Vec::new()
    }
}

fn patterns<'a>(
    doc: &'a Document,
    key: &str,
    expr: &Expr,
    goal: &Obligation,
    arm: Option<(&str, &Case)>,
) -> Result<Prepared<'a>, String> {
    let Some(groups) = doc.triggers.get(key) else {
        return Ok(Prepared::default());
    };
    let source = doc
        .trigger_binders
        .get(key)
        .ok_or("Missing trigger binder scope")?;
    pattern::prepare(groups, source, expr, goal, arm)
}

pub fn lower(doc: &Document, goal: &Obligation, limit: u32) -> Result<Query, String> {
    let mut q = Query {
        reserved: goal.reserved.clone(),
        script: format!("; caffeine-close\n; rlimit {limit}\n"),
        ..Query::default()
    };
    if let Some(text) = &doc.snapshot {
        let body = snapshot::reopen(text)?;
        q.origins = body
            .lines()
            .filter(|line| line.starts_with("(assert "))
            .enumerate()
            .map(|(i, _)| format!("Copied assertion {}", i + 1))
            .collect();
        if doc
            .annotations
            .iter()
            .flat_map(|a| [a.qid.as_deref(), a.skid.as_deref()])
            .flatten()
            .any(|id| id.starts_with('#'))
        {
            q.warnings.push("Numeric quantifier identifiers reopen as text in the Z3 query. Their spelling is preserved, but their internal kind changes.".into());
        }
        q.display.clone_from(text);
        q.script.push_str(&body);
        return Ok(q);
    }
    ordinary(doc, goal, q)
}

fn ordinary(doc: &Document, goal: &Obligation, mut q: Query) -> Result<Query, String> {
    let (idx, d) = doc
        .decls
        .iter()
        .enumerate()
        .find(|(_, d)| d.name == goal.theorem)
        .ok_or("missing theorem")?;
    let prefix = &doc.decls[..idx];
    let DeclKind::Theorem {
        params,
        requires,
        proof,
        goal: source_goal,
    } = &d.kind
    else {
        return Err("expected theorem".into());
    };
    let scope = CaseScope::read(goal, params, requires, &proof.kind);
    q.declarations(prefix, goal)?;
    q.locals(goal, &scope.order);
    if !q.display.is_empty() {
        q.display.push('\n');
    }
    q.display.push_str("theorem {\n");
    q.globals(doc, goal, prefix)?;
    q.hypotheses(doc, goal, prefix, requires, scope)?;
    let source = align_binders(binders(prefix, source_goal), &goal.goal);
    let neg = Expr::Imp(Box::new(goal.goal.clone()), Box::new(Expr::False));
    q.assert(
        "Negated goal".into(),
        "",
        &source,
        &Prepared::default(),
        &neg,
    );
    q.display.push_str("\n    show false\n}\n");
    if q.uses_definition {
        q.warnings
            .push("Unexpanded definition calls are uninterpreted in Z3.".into());
    }
    Ok(q)
}
