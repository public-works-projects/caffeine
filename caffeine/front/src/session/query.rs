mod facts;
mod ranks;
mod scope;
#[cfg(test)]
mod tests;

use super::encode::{Formula, binders, symbol};
use super::pattern::{self, Prepared};
use crate::parser::Document;
use caffeine_discovery::snapshot;
use caffeine_kernel::{
    Obligation,
    syntax::{Case, Decl, DeclKind, Expr, Param, ProofKind},
};
use std::collections::BTreeSet;
use std::fmt::Write;

#[derive(Default)]
pub struct Query {
    pub(super) plan: super::recursive::Plan,
    pub order: super::hints::Order,
    pub script: String,
    pub display: String,
    pub aliases: Vec<String>,
    pub allowed: super::hints::Allowed,
    /// One reason per declaration in the displayed Caffeine preamble.
    pub declaration_origins: Vec<String>,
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
        if let ProofKind::Induction { var, cases, .. } | ProofKind::Match { var, cases, .. } = proof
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
        requires: &[(String, Expr)],
        scope: CaseScope<'_>,
    ) -> Result<(), String> {
        let mut extra = goal.hypotheses.keys().collect::<Vec<_>>();
        extra.sort_unstable_by_key(|name| {
            guard_index(name).map_or((name.as_str(), 0), |index| ("$guard.", index))
        });
        let mut seen = BTreeSet::new();
        for n in scope.labels.iter().copied().chain(extra) {
            if let Some(expr) = goal.hypotheses.get(n)
                && seen.insert(n)
            {
                let source = hypothesis_binders(requires, n, expr);
                let key = format!("{}/{n}", goal.theorem);
                let label = if n.starts_with('$') { "" } else { n };
                let origin = hypothesis_origin(n, goal, &scope);
                let groups = patterns(doc, &key, expr, goal, scope.arm)?;
                self.assert(origin, label, &source, &groups, expr);
            }
        }
        Ok(())
    }
}

fn guard_index(name: &str) -> Option<usize> {
    name.strip_prefix("$guard.")?.parse().ok()
}

fn hypothesis_origin(name: &str, goal: &Obligation, scope: &CaseScope<'_>) -> String {
    for (prefix, kind) in [
        ("$check.", "Checked statement"),
        ("$prefix.", "Shared checked statement"),
    ] {
        if let Some(index) = name
            .strip_prefix(prefix)
            .and_then(|s| s.parse::<usize>().ok())
            .and_then(|index| index.checked_add(1))
        {
            return format!("{kind} {index}");
        }
    }
    if let (Some(index), Some(arm)) = (guard_index(name), goal.case.as_deref()) {
        if matches!(arm, "Less" | "Equal" | "Greater") {
            return format!("Comparison · {arm}");
        }
        return if matches!(arm, "if" | "else") {
            format!("Branch guard · {arm}")
        } else {
            format!("Branch guard {} · {arm}", index + 1)
        };
    }
    if name.starts_with('$') {
        "Unlabelled premise".into()
    } else if scope
        .arm
        .is_some_and(|(_, arm)| arm.hypotheses.iter().any(|label| label == name))
    {
        format!("Induction hypothesis {name}")
    } else {
        format!("Premise {name}")
    }
}

fn hypothesis_binders(requires: &[(String, Expr)], name: &str, expr: &Expr) -> Vec<Param> {
    let source = requires
        .iter()
        .find(|(key, _)| key == name)
        .map(|(_, expr)| binders(expr))
        .unwrap_or_else(|| {
            requires
                .iter()
                .flat_map(|(_, expr)| binders(expr))
                .collect()
        });
    // A normalized substitution can introduce or duplicate binders. In a
    // different-length sequence the source position is not a naming hint.
    align_binders(source, expr)
}

fn align_binders(source: Vec<Param>, expr: &Expr) -> Vec<Param> {
    if source.len() == binders(expr).len() {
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
    pattern::prepare(groups, source, expr, goal, arm, key.contains('/'))
}

#[cfg(test)]
pub fn lower(doc: &Document, goal: &Obligation, limit: u32) -> Result<Query, String> {
    prepare(doc, goal, limit, Default::default())
}

pub(super) fn prepare(
    doc: &Document,
    goal: &Obligation,
    limit: u32,
    plan: super::recursive::Plan,
) -> Result<Query, String> {
    let mut q = Query {
        plan,
        script: format!("; caffeine-close\n; rlimit {limit}\n"),
        ..Query::default()
    };
    if q.plan.limited {
        let (trials, arity) = (super::recursive::TRIALS, super::recursive::ARITY);
        q.warnings.push(format!("Structural search was limited to {trials} trials per case and at most {arity} arguments per call."));
    }
    if let Some(text) = &doc.snapshot {
        let body = snapshot::reopen(text)?;
        q.copied_declarations(&doc.decls);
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
    let d = doc
        .decls
        .iter()
        .find(|d| d.name == goal.theorem)
        .ok_or("missing theorem")?;

    let DeclKind::Theorem {
        params,
        requires,
        proof,
        goal: source_goal,
    } = &d.kind
    else {
        return Err("expected theorem".into());
    };
    let scope = CaseScope::read(goal, params, requires, &proof.body().kind);
    let selection = q.select(doc, goal)?;
    q.reserved = selection.reserved;
    q.declarations(&selection.declarations, goal)?;
    q.locals(goal, &scope.order);
    if !q.display.is_empty() {
        q.display.push('\n');
    }
    q.display.push_str("spec {\n");
    q.offered(doc, goal, &selection.offered)?;
    q.instances(goal);
    q.hypotheses(doc, goal, requires, scope)?;
    let source = if goal.check.is_some() {
        vec![]
    } else {
        align_binders(binders(source_goal), &goal.goal)
    };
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
            .push("Only explicit equations constrain definition calls in this query.".into());
    }
    Ok(q)
}
