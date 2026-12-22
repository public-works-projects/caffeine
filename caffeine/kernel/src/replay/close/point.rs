//! Read-only inspection of a prefix of the same replay used by checking.
//! [NielsonEtAl1999] F. Nielson, H. R. Nielson and C. Hankin, Principles
//! of Program Analysis, §§1.2–1.3, pp. 3–5. Use block entry and exit
//! points for exact proof prefixes. No data-flow join across siblings.
mod guarded;
use super::{Context, Evidence, Leaf, Outcome, Replay, Term};
use crate::groups::Group;
use crate::replay::{prepare, prepare_group};
use crate::syntax::{Decl, DeclKind, Proof, ProofKind};
use crate::{FactOrigin, Names, ProgramPoint, ProofScope, Result, Theory, VisibleFact};

pub(crate) fn scope_at(
    theory: &Theory,
    decl: &Decl,
    group: Option<&Group<'_>>,
    point: ProgramPoint<'_>,
) -> Result<ProofScope> {
    let (prepared, proof) = if let Some(group) = group {
        prepare_group(theory, decl, group)?
    } else {
        let DeclKind::Theorem {
            params,
            requires,
            goal,
            proof,
        } = &decl.kind
        else {
            return Err(decl.pos.error("expected a spec with a proof"));
        };
        (prepare(theory, decl, params, requires, goal)?, proof)
    };
    let mut cx = prepared.cx;
    let mut target = prepared.goal;
    let mut block = proof.body();
    if matches!(block.kind, ProofKind::Guarded { .. }) {
        let reserved = cx.reserved_names(&decl.name);
        return guarded::at(&cx, block, &target, &reserved, point);
    }
    let mut path = Vec::new();
    for &index in point.path {
        let (child, case, goal) = cx.arm_at(block, &target, index)?;
        path.push(case.constructor.clone());
        cx = child;
        target = goal;
        block = &case.proof;
    }
    let reserved = cx.reserved_names(&decl.name);
    inspect_block(&cx, block, &target, path, &reserved, point)
}

fn inspect_block(
    cx: &Context<'_>,
    block: &Proof,
    target: &Term,
    path: Vec<String>,
    reserved: &Names,
    point: ProgramPoint<'_>,
) -> Result<ProofScope> {
    let mut scope = initial(cx, target, path, reserved);
    match &block.kind {
        ProofKind::Close { lines, complete } if !point.after_split => {
            if point.lines > lines.len()
                || point.closed && (!complete || point.lines != lines.len())
            {
                return Err(block.pos.error("invalid proof boundary"));
            }
            let replay = Replay::new(cx, target, lines);
            prefix(
                &mut scope,
                replay,
                target,
                lines,
                point.lines,
                point.closed,
                reserved,
            );
        }
        ProofKind::Match { close, .. } | ProofKind::Induction { close, .. }
            if point.lines == 0 && (!point.closed || point.after_split && *close) =>
        {
            if point.after_split {
                let outer = if point.closed {
                    Outer::Passed
                } else if *close {
                    Outer::Pending
                } else {
                    Outer::Absent
                };
                after_split(cx, block, target, reserved, &mut scope, outer);
            }
        }
        _ => return Err(block.pos.error("invalid proof boundary")),
    }
    Ok(scope)
}

fn prefix<'a, 'p>(
    scope: &mut ProofScope,
    mut replay: Replay<'a, 'p>,
    target: &Term,
    lines: &'p [crate::syntax::ProofLine],
    count: usize,
    closed: bool,
    reserved: &Names,
) -> Option<Replay<'a, 'p>> {
    for (i, line) in lines[..count].iter().enumerate() {
        let mut record = |event: Evidence<'_>| append(scope, reserved, i, event);
        scope.error = match replay.advance(line, &mut record) {
            Ok(None) => continue,
            Ok(Some(open)) => {
                if let Some((index, _, claim)) = open.checkpoint {
                    show_statement(scope, index, claim, reserved);
                }
                Some(open.message)
            }
            Err(e) => {
                if let Some((index, _)) = replay.pending() {
                    show_statement(scope, index, None, reserved);
                }
                Some(e.message)
            }
        };
        return None;
    }
    if let Some((index, claim)) = replay.next_statement() {
        show_statement(scope, index, claim, reserved);
    }
    if closed {
        match replay.finish(target, true) {
            Outcome::Checked(_) => scope.goals.clear(),
            Outcome::Open(open) => scope.error = Some(open.message),
        }
        None
    } else {
        Some(replay)
    }
}

fn show_statement(scope: &mut ProofScope, index: usize, claim: Option<Term>, reserved: &Names) {
    scope.check = Some(index);
    let text = claim.map_or_else(
        || "Pending statement (target unavailable at this point)".into(),
        |claim| claim.display_in(reserved).to_string(),
    );
    scope.goals.insert(0, text);
}

fn initial(cx: &Context<'_>, goal: &Term, path: Vec<String>, reserved: &Names) -> ProofScope {
    let mut facts = Vec::new();
    let premise = cx
        .premise_order
        .iter()
        .collect::<std::collections::BTreeSet<_>>();
    for name in cx
        .premise_order
        .iter()
        .chain(cx.proofs.keys().filter(|n| !premise.contains(n)))
    {
        facts.push(VisibleFact {
            kind: if premise.contains(name) {
                "premise"
            } else {
                "induction"
            },
            label: Some(name.clone()),
            text: cx.proofs[name].display_in(reserved).to_string(),
            local_to_goal: false,
            origin: if premise.contains(name) {
                FactOrigin::Premise
            } else {
                FactOrigin::Induction
            },
        });
    }
    ProofScope {
        path,
        check: None,
        facts,
        goals: vec![goal.display_in(reserved).to_string()],
        error: None,
    }
}

fn append(scope: &mut ProofScope, reserved: &Names, index: usize, event: Evidence<'_>) {
    let mut push = |kind, label, value: &Term, local_to_goal| {
        scope.facts.push(VisibleFact {
            kind,
            label,
            text: value.display_in(reserved).to_string(),
            local_to_goal,
            origin: FactOrigin::Line(index),
        });
    };
    match event {
        Evidence::Statement(_, claim) => {
            scope
                .facts
                .retain(|fact| !fact.local_to_goal || matches!(fact.origin, FactOrigin::Prefix(_)));
            scope.facts.push(VisibleFact {
                kind: "statement",
                label: None,
                text: claim.display_in(reserved).to_string(),
                local_to_goal: false,
                origin: FactOrigin::Line(index),
            });
        }
        Evidence::Arithmetic(step, term, private) => {
            push("arithmetic", Some(step.name.clone()), term, private);
        }
        Evidence::Application(_, instance, _) => {
            for fact in &instance.facts {
                push("use", None, fact, false);
            }
        }
    }
}

enum Outer {
    Absent,
    Pending,
    Passed,
}

// Outside the split, no sibling's local facts escape. Include every
// outstanding arm, even if one earlier arm had a malformed proof line.
fn after_split(
    cx: &Context<'_>,
    block: &Proof,
    target: &Term,
    reserved: &Names,
    scope: &mut ProofScope,
    outer: Outer,
) {
    let mut goals = Vec::new();
    let result = cx.induction_cases(block, target, &mut Vec::new(), |branch, case, goal, _| {
        let leaf = Leaf::new(
            &case.proof,
            matches!(outer, Outer::Passed).then_some(case.pos),
        )?;
        let name = &case.constructor;
        let error = match inspect_arm(branch, leaf, goal, matches!(outer, Outer::Pending)) {
            Ok(Some(Outcome::Checked(_))) => return Ok(()),
            Ok(Some(Outcome::Open(open))) => {
                if let Some((_, _, Some(claim))) = open.checkpoint {
                    goals.push(format!("{name}: close {}", claim.display_in(reserved)));
                }
                Some(open.message)
            }
            Ok(None) => None,
            Err(error) => Some(error.message),
        };
        goals.push(format!("{name}: {}", goal.display_in(reserved)));
        if let Some(error) = error {
            scope
                .error
                .get_or_insert_with(|| format!("{name}: {error}"));
        }
        Ok(())
    });
    match result {
        Ok(()) => scope.goals = goals,
        Err(e) => scope.error = Some(e.message),
    }
}

// Between the split and its close, validate each prefix but leave
// its result pending unless this arm already checked it locally.
fn inspect_arm(
    cx: &Context<'_>,
    leaf: Leaf<'_>,
    goal: &Term,
    awaiting_close: bool,
) -> Result<Option<Outcome>> {
    if leaf.complete || !awaiting_close {
        return cx.close_outcome(leaf, goal).map(Some);
    }
    let mut replay = Replay::new(cx, goal, leaf.lines);
    Ok(replay
        .run(leaf.lines, |_| {})?
        .map(|open| cx.explained(open)))
}
