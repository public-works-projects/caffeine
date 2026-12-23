//! Source inspection for TERM-SPLIT. A failed prefix is the furthest
//! available state, even when the cursor is inside a descendant arm.
use super::super::guards::{Arm, resolve};
use super::{
    Context, FactOrigin, Leaf, Names, Outcome, Outer, ProgramPoint, Proof, ProofKind, ProofScope,
    Replay, Result, Term, VisibleFact, initial, note_arm, prefix,
};
use std::borrow::Cow;

pub(super) fn at(
    cx: &Context<'_>,
    block: &Proof,
    target: &Term,
    reserved: &Names,
    point: ProgramPoint<'_>,
) -> Result<ProofScope> {
    let ProofKind::Guarded {
        prefix: lines,
        test,
        close,
        ..
    } = &block.kind
    else {
        return Err(block.pos.error("expected guarded proof"));
    };
    // The cursor still belongs to its written arm if the common
    // prefix fails. Only the new facts depend on successful replay.
    let path = match point.path {
        [] => vec![],
        [index] => vec![
            test.arm_name(*index)
                .ok_or_else(|| block.pos.error("unknown guard arm"))?,
        ],
        _ => return Err(block.pos.error("invalid guard path")),
    };
    let mut scope = initial(cx, target, path, reserved);
    let top = point.path.is_empty();
    let count = if top { point.lines } else { lines.len() };
    if count > lines.len()
        || top
            && (point.after_split && count != lines.len()
                || point.closed && (!point.after_split || !close))
    {
        return Err(block.pos.error("invalid split boundary"));
    }
    let replay = Replay::new(cx, target, lines);
    let Some(start) = prefix(&mut scope, replay, target, lines, count, None, reserved) else {
        mark_inherited(&mut scope);
        return Ok(scope);
    };
    if top && !point.after_split {
        return Ok(scope);
    }
    let arms = match resolve(&start, block) {
        Ok(arms) => arms,
        Err(e) => {
            mark_inherited(&mut scope);
            scope.fail(e);
            return Ok(scope);
        }
    };
    if top {
        let outer = if point.closed {
            Outer::Passed
        } else if *close {
            Outer::Pending
        } else {
            Outer::Absent
        };
        return joined(scope, start, arms, target, reserved, outer);
    }
    inside(scope, start, &arms[point.path[0]], target, reserved, point)
}

fn inside<'p>(
    mut scope: ProofScope,
    start: Replay<'_, 'p>,
    arm: &Arm<'p>,
    target: &Term,
    reserved: &Names,
    point: ProgramPoint<'_>,
) -> Result<ProofScope> {
    let leaf = Leaf::new(&arm.source.proof, None)?;
    if point.after_split
        || point.lines > leaf.lines.len()
        || point.closed && (!leaf.complete || point.lines != leaf.lines.len())
    {
        return Err(arm.source.pos.error("invalid arm boundary"));
    }
    let replay = start.branch(leaf.lines, arm)?;
    scope.bindings.extend(arm.fields.clone());
    let mut reserved = Cow::Borrowed(reserved);
    if !arm.fields.is_empty() {
        reserved.to_mut().extend(arm.fields.keys().cloned());
    }
    add_guard(&mut scope, arm, &reserved);
    prefix(
        &mut scope,
        replay,
        target,
        leaf.lines,
        point.lines,
        point.closed.then_some(leaf.pos),
        &reserved,
    );
    if scope.check.is_some() {
        scope
            .facts
            .retain(|f| !(matches!(f.origin, FactOrigin::Prefix(_)) && f.local_to_goal));
    }
    Ok(scope)
}

fn mark_inherited(scope: &mut ProofScope) {
    for fact in &mut scope.facts {
        if let FactOrigin::Line(index) = fact.origin {
            fact.origin = FactOrigin::Prefix(index);
        }
    }
}

fn add_guard(scope: &mut ProofScope, arm: &Arm<'_>, reserved: &Names) {
    mark_inherited(scope);
    for (i, fact) in arm.guards.iter().enumerate() {
        scope.facts.push(VisibleFact {
            kind: "guard",
            label: None,
            text: fact.guard_text(reserved),
            local_to_goal: false,
            origin: FactOrigin::Guard(i),
            licensed_by: None,
        });
    }
}

fn joined<'p>(
    mut scope: ProofScope,
    start: Replay<'_, 'p>,
    arms: Vec<Arm<'p>>,
    target: &Term,
    reserved: &Names,
    outer: Outer,
) -> Result<ProofScope> {
    let mut goals = Vec::new();
    for arm in arms {
        let name = &arm.name;
        let covered = matches!(outer, Outer::Passed).then_some(arm.source.pos);
        let leaf = Leaf::new(&arm.source.proof, covered)?;
        let mut child = start.branch(leaf.lines, &arm)?;
        let outcome = match child.run(leaf.lines, |_| {}) {
            Err(error) => Err(error),
            Ok(Some(open)) => Ok(Some(Outcome::Open(open))),
            Ok(None) if !leaf.complete && matches!(outer, Outer::Pending) => Ok(None),
            Ok(None) => Ok(Some(child.finish(target, leaf.complete))),
        };
        note_arm(
            &mut scope, &mut goals, name, target, reserved, leaf.pos, outcome,
        );
    }
    scope.goals = goals;
    Ok(scope)
}
