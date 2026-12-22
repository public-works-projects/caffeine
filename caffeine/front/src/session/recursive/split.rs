//! TERM-SPLIT. A bounded fallback for a direct numeric proof. Try the
//! parent's floor or one side of a disjunction as an explicit conditional.
//! A guard is a guess. Neither child may rely on the other's working.
use super::{plan, with_arithmetic};
use crate::parser::{self, Document, Slot};
use crate::session::{arithmetic, hints, progress, query::Query};
use caffeine_kernel::{
    CloseCase, Obligation, close_cases,
    syntax::{DeclKind, Expr, Level, ProofKind},
};

const GUARDS: usize = 4;
const ROOTS: usize = 32;

pub(in crate::session) fn split(
    source: &str,
    doc: &Document,
    slot: &Slot,
    goal: &Obligation,
) -> Option<(String, Vec<String>)> {
    if slot.case.is_some() || slot.check.is_some() {
        return None;
    }
    let decl = doc.decls.iter().find(|d| d.name == goal.theorem)?;
    let DeclKind::Theorem { proof, .. } = &decl.kind else {
        return None;
    };
    let ProofKind::Measured { measure, .. } = &proof.kind else {
        return None;
    };
    if !matches!(proof.body().kind, ProofKind::Close { .. }) {
        return None;
    }
    guards(goal, &measure.levels)
        .into_iter()
        .find_map(|guard| attempt(source, slot, &guard))
}

fn guards(goal: &Obligation, levels: &[Level]) -> Vec<String> {
    let mut out = Vec::new();
    if let Some(floor) = levels.iter().find_map(|level| match level {
        Level::Integer(term) => arithmetic::source::rendered(goal, term),
        _ => None,
    }) {
        out.push(format!("0 <= {floor}"));
    }
    let instances = goal.instances.iter().take(ROOTS).flat_map(|(_, _, fs)| fs);
    for expr in goal
        .hypotheses
        .values()
        .take(ROOTS)
        .chain(instances.take(ROOTS))
    {
        let Expr::Or(left, right) = expr else {
            continue;
        };
        for side in [left, right] {
            if let Expr::App(op, _) = side.as_ref()
                && matches!(op.as_str(), "$int.lt" | "$int.le" | "$int.gt" | "$int.ge")
                && let Some(text) = arithmetic::source::rendered(goal, side)
            {
                let guard = text
                    .strip_prefix('(')
                    .and_then(|s| s.strip_suffix(')'))
                    .unwrap_or(&text)
                    .to_owned();
                if !out.contains(&guard) {
                    out.push(guard);
                    if out.len() == GUARDS {
                        return out;
                    }
                }
            }
        }
    }
    out
}

fn attempt(source: &str, slot: &Slot, guard: &str) -> Option<(String, Vec<String>)> {
    let skeleton = parser::insert_working(source, slot, &conditional(guard, &[], &[]));
    let doc = parser::parse(&skeleton).ok()?;
    let cases = close_cases(&doc.decls, &slot.theorem).ok()?;
    let [yes, no] = cases.as_slice() else {
        return None;
    };
    let positive = arm(&skeleton, &doc, yes)?;
    let negative = arm(&skeleton, &doc, no)?;
    let lines = conditional(guard, &positive, &negative);
    let updated = parser::insert_working(source, slot, &lines);
    let doc = parser::parse(&updated).ok()?;
    let combined = close_cases(&doc.decls, &slot.theorem).ok()?;
    progress::completed_split(&combined).then_some((updated, lines))
}

fn conditional(guard: &str, yes: &[String], no: &[String]) -> Vec<String> {
    let nest = |line: &String| format!("    {line}");
    let mut lines = vec![format!("if {guard} {{")];
    lines.extend(yes.iter().map(nest));
    if !no.is_empty() {
        lines.push("} else {".into());
        lines.extend(no.iter().map(nest));
    }
    lines.push("}".into());
    lines
}

fn arm(source: &str, doc: &Document, case: &CloseCase) -> Option<Vec<String>> {
    if case.interrupted_at.is_some() || case.decrease.is_some() || case.goal.check.is_some() {
        return None;
    }
    if !case.needs_search {
        return Some(vec![]);
    }
    let goal = &case.goal;
    let slot = doc.slots.iter().find(|s| s.matches(goal))?;
    // The parent's solver trace describes a different context. Use only
    // the child's own source rows and independently replayed calls.
    let mut local = Query::default();
    local.plan = plan(source, doc, goal, true);
    if let Some(proposal) = hints::from_query(source, doc, slot, goal, &[], &local).proposal {
        return Some(proposal.lines);
    }
    if let Some((working, _)) = arithmetic::suggest(goal, &[], &[], |lines| {
        hints::replay_lines(source, slot, lines) == Some(true)
    }) {
        return Some(working);
    }
    Some(with_arithmetic(source, slot, goal, &local.plan)?.lines)
}
