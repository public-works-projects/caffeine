mod facts;
mod hypotheses;
use hypotheses::CaseScope;
mod polymorphic;
use polymorphic::Display;
mod ranks;
mod scope;
#[cfg(test)]
mod tests;

use super::encode::{Formula, Ranks, SortNames, SortView, binders, query_source_name, symbol};
use super::pattern::{self, Prepared};
use crate::parser::Document;
use caffeine_discovery::snapshot;
use caffeine_kernel::{
    Obligation,
    syntax::{Decl, DeclKind, Expr, Param},
};
use std::collections::BTreeSet;
use std::fmt::Write;
use std::ops::Range;

struct Origin {
    label: String,
    span: Option<Range<usize>>,
}

impl From<String> for Origin {
    fn from(label: String) -> Self {
        Self { label, span: None }
    }
}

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
    /// Assertion-aligned spans in the parsed document's coordinates.
    pub(super) origin_spans: Vec<Option<Range<usize>>>,
    pub warnings: Vec<String>,
    definitions: BTreeSet<String>,
    uses_definition: bool,
    reserved: BTreeSet<String>,
    schemes: Ranks,
    pub(super) rigids: SortNames,
    // Native type variables for each admitted offer in source binder order.
    pub(super) sort_offers: std::collections::BTreeMap<String, Vec<String>>,
    displayed_sorts: SortNames,
    next_sort_variable: usize,
    source_document: bool,
    ordering_prelude: bool,
    signed_bytes: usize,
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
        origin: impl Into<Origin>,
        name: &str,
        src: &[Param],
        patterns: &Prepared<'_>,
        expr: &Expr,
    ) -> Result<(), String> {
        let display = self.assertion(origin, name, src, patterns, expr, None)?;
        writeln!(self.display, "    {display}").unwrap();
        Ok(())
    }

    fn assertion(
        &mut self,
        origin: impl Into<Origin>,
        name: &str,
        src: &[Param],
        patterns: &Prepared<'_>,
        expr: &Expr,
        sorts: Option<(&SortNames, &SortNames)>,
    ) -> Result<String, String> {
        let (formula, display) =
            self.encode_assertion(origin.into(), name, src, patterns, expr, sorts)?;
        writeln!(self.script, "(assert {formula})").unwrap();
        Ok(display)
    }

    fn encode_assertion(
        &mut self,
        origin: Origin,
        name: &str,
        src: &[Param],
        patterns: &Prepared<'_>,
        expr: &Expr,
        sorts: Option<(&SortNames, &SortNames)>,
    ) -> Result<(String, String), String> {
        let mut sender = Formula::new(
            &self.reserved,
            &self.definitions,
            name,
            src,
            patterns,
            &self.schemes,
            &mut self.signed_bytes,
        );
        let (native, source) = sorts.unwrap_or((&self.rigids, &self.displayed_sorts));
        let (formula, display) = sender.encode(
            expr,
            &SortView {
                native,
                source,
                metadata: !self.source_document,
            },
        )?;
        if !name.is_empty() {
            self.order.insert(name.into(), sender.order);
        }
        self.aliases.extend(
            sender
                .aliases
                .into_iter()
                .map(|alias| format!("{} · {alias}", origin.label)),
        );
        self.uses_definition |= sender.uses_definition;
        self.origins.push(origin.label);
        self.origin_spans.push(origin.span);
        Ok((formula, display))
    }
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
    arm: Option<pattern::Arm<'_>>,
    ranks: &Ranks,
) -> Result<Prepared<'a>, String> {
    let Some(groups) = doc.triggers.get(key) else {
        return Ok(Prepared::default());
    };
    let source = doc
        .trigger_binders
        .get(key)
        .ok_or("Missing trigger binder scope")?;
    pattern::prepare(groups, source, expr, goal, arm, key.contains('/'), ranks)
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
        q.warnings.push(format!("Recursive search was limited to {trials} trials per case and at most {arity} arguments per call."));
    }
    if let Some(text) = &doc.snapshot {
        let body = snapshot::reopen(text)?;
        if doc
            .decls
            .iter()
            .any(|d| matches!(d.name.as_str(), "$int.div" | "$int.mod"))
        {
            q.warnings.push("This copied query preserves native Z3 division. At zero, native div and mod have unspecified values. Named Caffeine specs use quotient 0 and the dividend as remainder.".into());
        }
        if doc.decls.iter().any(|d| d.name == "$real.div") {
            q.warnings.push("This copied query preserves native Z3 Real division. Its value at zero is unspecified. Named Caffeine specs use 0.0.".into());
        }
        if snapshot::reopens_as_division(text) {
            q.warnings.push("A Real numeral without a readable decimal reopens in Z3 as an exact division application with the same value. This changes the Parsed term shape.".into());
        }
        q.copied_declarations(&doc.decls);
        q.origins = body
            .lines()
            .filter(|line| line.starts_with("(assert "))
            .enumerate()
            .map(|(i, _)| format!("Copied assertion {}", i + 1))
            .collect();
        q.origin_spans.resize(q.origins.len(), None);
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
        .ok_or("missing spec")?;

    let DeclKind::Theorem {
        params,
        requires,
        proof,
        goal: source_goal,
    } = &d.kind
    else {
        return Err("expected a spec with a proof".into());
    };
    let scope = CaseScope::read(goal, params, requires, &proof.body().kind);
    q.ordering_prelude = doc.has_ordering();
    let selection = q.select(
        doc,
        goal,
        &d.sort_params,
        scope
            .arm
            .map(|arm| (arm.scrutinee.name.as_str(), arm.scrutinee.sort.as_str())),
    )?;
    q.source_document = polymorphic::named_view(doc, &d.sort_params, &selection);
    q.reserved = selection.reserved;
    q.rigid_sorts(&d.sort_params);
    q.declarations(&selection.declarations, goal)?;
    q.locals(goal, &scope.order);
    let display = q.open_display(doc, goal, &selection.offered)?;
    if let Some((label, equation)) = selection.compare {
        q.checked_compare(label, equation)?;
    }
    q.offered(doc, goal, &selection.offered)?;
    q.instances(doc, goal)?;
    q.hypotheses(doc, goal, requires, scope)?;
    q.finish_goal(doc, goal, source_goal, display)?;
    if q.uses_definition {
        q.warnings
            .push("Only explicit equations constrain definition calls in this query.".into());
    }
    Ok(q)
}

impl Query {
    fn finish_goal(
        &mut self,
        doc: &Document,
        goal: &Obligation,
        source_goal: &Expr,
        display: Option<Display>,
    ) -> Result<(), String> {
        let source = if goal.check.is_some() {
            vec![]
        } else {
            align_binders(binders(source_goal), &goal.goal)
        };
        let (smt, shown) = self.encode_assertion(
            Origin {
                label: "Negated goal".into(),
                span: match goal.check {
                    Some(check) => doc.checkpoint_span(&goal.theorem, goal.case.as_deref(), check),
                    None => doc.goal_span(&goal.theorem),
                },
            },
            "",
            &source,
            &Prepared::default(),
            &goal.goal,
            None,
        )?;
        writeln!(self.script, "(assert (not {smt}))").unwrap();
        if display.is_none() {
            writeln!(self.display, "    (not {shown})").unwrap();
        }
        self.finish_display(display, &shown);
        if self.ordering_prelude && !self.source_document {
            self.aliases
                .extend(snapshot::aliases(&self.display).unwrap_or_default());
        }
        if self.signed_bytes != 0 && !self.source_document {
            snapshot::reopen(&self.display).map_err(|error| {
                format!("Expanded signed division query cannot be reopened: {error}")
            })?;
        }
        Ok(())
    }
}
