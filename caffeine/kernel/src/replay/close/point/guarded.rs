//! Source inspection for TERM-SPLIT. A failed prefix is the furthest
//! available state, even when the cursor is inside a descendant arm.
use super::super::guards::{Arm, resolve};
use super::{
    Context, FactOrigin, Leaf, Names, Outcome, Outer, ProgramPoint, Proof, ProofKind, ProofScope,
    Replay, Result, Term, VisibleFact, initial, prefix,
};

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
    let Some(start) = prefix(&mut scope, replay, target, lines, count, false, reserved) else {
        mark_inherited(&mut scope);
        return Ok(scope);
    };
    if top && !point.after_split {
        return Ok(scope);
    }
    let arms = match resolve(&start.scope, block) {
        Ok(arms) => arms,
        Err(e) => {
            mark_inherited(&mut scope);
            scope.error = Some(e.message);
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
    let replay = start.branch(leaf.lines, &arm.name, &arm.guards, arm.source.pos)?;
    add_guard(&mut scope, arm, reserved);
    prefix(
        &mut scope,
        replay,
        target,
        leaf.lines,
        point.lines,
        point.closed,
        reserved,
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
            text: fact.display_in(reserved).to_string(),
            local_to_goal: false,
            origin: FactOrigin::Guard(i),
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
    scope.goals.clear();
    for arm in arms {
        let name = &arm.name;
        let leaf = Leaf::new(&arm.source.proof, None)?;
        let mut child = start.branch(leaf.lines, name, &arm.guards, arm.source.pos)?;
        let error = match child.run(leaf.lines, |_| {}) {
            Err(error) => Some(error.message),
            Ok(Some(open)) => {
                if let Some((_, _, Some(claim))) = open.checkpoint {
                    scope
                        .goals
                        .push(format!("{name}: close {}", claim.display_in(reserved)));
                }
                Some(open.message)
            }
            Ok(None) if !leaf.complete && matches!(outer, Outer::Pending) => None,
            Ok(None) => match child.finish(target, leaf.complete || matches!(outer, Outer::Passed))
            {
                Outcome::Checked(_) => continue,
                Outcome::Open(open) => Some(open.message),
            },
        };
        scope
            .goals
            .push(format!("{name}: {}", target.display_in(reserved)));
        if let Some(error) = error {
            scope
                .error
                .get_or_insert_with(|| format!("{name}: {error}"));
        }
    }
    Ok(scope)
}
