//! TERM-SPLIT. A bounded fallback for a direct numeric proof. Try the
//! parent's floor or one side of a disjunction as an explicit conditional.
//! A guard is a guess. Neither child may rely on the other's working.
use super::{finish::source_working, plan, with_arithmetic};
use crate::parser::{self, Document, Slot};
use crate::session::{arithmetic, hints, progress, query::Query};
use crate::trace::Trace;
use caffeine_kernel::{
    CloseCase, Obligation, close_cases,
    syntax::{DeclKind, Expr, Level, ProofKind},
};
use serde_json::json;

const GUARDS: usize = 4;
const ROOTS: usize = 32;

pub(in crate::session) fn split(
    source: &str,
    doc: &Document,
    slot: &Slot,
    goal: &Obligation,
    trace: &Trace,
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
    let search = trace.start("recursive_split", json!({"spec": goal.theorem}));
    let guards = guards(goal, &measure.levels);
    let available = guards.len();
    let mut attempted = 0;
    let result = guards.into_iter().find_map(|(origin, guard)| {
        attempted += 1;
        let step = trace.start("recursive_guard", json!({"source": origin, "guard": guard}));
        let result = attempt(source, slot, &guard, trace);
        if let Some((_, lines)) = &result {
            step.finish("accepted", json!({"lines": lines}));
        } else {
            step.finish("rejected", json!({}));
        }
        result
    });
    search.cost(json!({"attempted": attempted, "available": available, "guard_limit": GUARDS}));
    let outcome = if result.is_some() {
        "ok"
    } else if attempted == GUARDS {
        "exhausted"
    } else {
        "abandoned"
    };
    search.finish(outcome, json!({}));
    result
}

fn guards(goal: &Obligation, levels: &[Level]) -> Vec<(&'static str, String)> {
    let mut out = Vec::new();
    if let Some(floor) = levels.iter().find_map(|level| match level {
        Level::Integer(term) => arithmetic::source::rendered(goal, term),
        _ => None,
    }) {
        out.push(("measure_floor", format!("0 <= {floor}")));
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
                if !out.iter().any(|(_, text)| *text == guard) {
                    out.push(("disjunction", guard));
                    if out.len() == GUARDS {
                        return out;
                    }
                }
            }
        }
    }
    out
}

fn attempt(source: &str, slot: &Slot, guard: &str, trace: &Trace) -> Option<(String, Vec<String>)> {
    let start = trace.start("recursive_split_replay", json!({"stage": "skeleton"}));
    let skeleton = parser::insert_working(source, slot, &conditional(guard, &[], &[]));
    let cases = opened(&skeleton, &slot.theorem);
    start.finish(if cases.is_some() { "ok" } else { "rejected" }, json!({}));
    let (doc, [yes, no]) = cases?;
    let positive = arm(&skeleton, &doc, &yes, trace)?;
    let negative = arm(&skeleton, &doc, &no, trace)?;
    let lines = conditional(guard, &positive, &negative);
    let replay = trace.start("recursive_split_replay", json!({"stage": "combined"}));
    let updated = parser::insert_working(source, slot, &lines);
    let checked = combined(&updated, &slot.theorem);
    replay.finish(if checked { "ok" } else { "rejected" }, json!({}));
    checked.then_some((updated, lines))
}

fn opened(source: &str, theorem: &str) -> Option<(Document, [CloseCase; 2])> {
    let doc = parser::parse(source).ok()?;
    let cases = close_cases(&doc.decls, theorem).ok()?;
    Some((doc, cases.try_into().ok()?))
}

fn combined(source: &str, theorem: &str) -> bool {
    let Ok(doc) = parser::parse(source) else {
        return false;
    };
    let Ok(cases) = close_cases(&doc.decls, theorem) else {
        return false;
    };
    progress::completed_split(&cases)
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

fn arm(source: &str, doc: &Document, case: &CloseCase, trace: &Trace) -> Option<Vec<String>> {
    let step = trace.start("recursive_arm", json!({"arm": case.goal.case}));
    if case.interrupted_at.is_some() || case.decrease.is_some() || case.goal.check.is_some() {
        step.finish("rejected", json!({"reason": "interrupted_prefix"}));
        return None;
    }
    if !case.needs_search {
        step.finish(
            "skipped",
            json!({"reason": "already_complete", "lines": []}),
        );
        return Some(vec![]);
    }
    let Some((origin, lines)) = arm_lines(source, doc, &case.goal, trace) else {
        step.finish("abandoned", json!({"reason": "no_working"}));
        return None;
    };
    step.finish("accepted", json!({"lines": lines, "source": origin}));
    Some(lines)
}

fn arm_lines(
    source: &str,
    doc: &Document,
    goal: &Obligation,
    trace: &Trace,
) -> Option<(&'static str, Vec<String>)> {
    let slot = doc.slots.iter().find(|s| s.matches(goal))?;
    // The parent's solver trace describes a different context. Use only
    // the child's own source rows and independently replayed calls.
    let mut local = Query::default();
    local.plan = plan(source, doc, goal, true, trace);
    if let Some(proposal) = hints::from_query(source, doc, slot, goal, &[], &local, trace).proposal
    {
        return Some(("local_discovery", proposal.lines));
    }
    if let Some(working) = source_working(source, slot, goal, &mut Vec::new(), trace) {
        return Some(("source_arithmetic", working));
    }
    Some((
        "recursive_arithmetic",
        with_arithmetic(source, slot, goal, &local.plan, trace)?.lines,
    ))
}
